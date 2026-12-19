import task;
import os;

type Request {
    cases {
        case Bytes;
        case Tick;
    }
}
fn Reply(q: Request) -> Type {
    match q {
        Request.Bytes {} => List[os.Byte],
        Request.Tick {} => Int,
    }
}
fn respond(q: Request) -> Reply(q) {
    match q {
        Request.Bytes {} => [0, 255, 65],
        Request.Tick {} => 3,
    }
}
static Ticket = task.Ticket[Request, Reply];
fn drive() ~> task.Driver[Request, Reply] {
    let stack = Ref.new[List[Ticket]]([]);
    let send = (t: Ticket) => Ref.set(stack, List[Ticket].Item { value: t, rest: Ref.get(stack) });
    task.Driver[Request, Reply] {
        submit: send,
        submit_cleanup: send,
        poll: () => task.Poll[Request, Reply].Pending {},
        wait_any: () => match Ref.get(stack) {
            List[Ticket].Empty {} => task.Poll[Request, Reply].Pending {},
            List[Ticket].Item { value: let t, rest: let rest } => {
                Ref.set(stack, rest);
                task.Poll[Request, Reply].Ready {
                    completed: task.Completed[Request, Reply] { ticket: t, reply: respond(t.request) },
                }
            },
        },
        cancel: t => {
            let ts = Ref.get(stack);
            Ref.set(stack, List.inductor[Ticket](_ => List[Ticket], [],
                (u, _, tail) => if t.same(u) { tail } else { List[Ticket].Item { value: u, rest: tail } }, ts));
            task.CancelOutcome[Request, Reply, t.request].Cancelled {}
        },
    }
}

static read = task.Task.request[Request, Reply](Request.Bytes {});
static tick = task.Task.request[Request, Reply](Request.Tick {});
fn race() ~> Int {
    let result = task.run(drive(), task.Task.race[Request, Reply, List[os.Byte], Int](read, tick));
    match result {
        Either.Left { ... } => 0,
        Either.Right { value: let n } => n,
    }
}
fn all() ~> Int {
    let count = task.Task.map[Request, Reply, List[os.Byte], Int](read,
        bytes => List.inductor[os.Byte](_ => Int, 0, (b, _, n) => b.value + n, bytes));
    let values = task.run(drive(), task.Task.all[Request, Reply, Int]([count, tick]));
    List.inductor[Int](_ => Int, 0, (x, _, n) => x + 1000 * n, values)
}
