import os;
import task;

# A sequential mock host. It accepts one exact invocation and echoes raw input.
type Tool {
    cases { case Filter; case Other; }
}
type Command {
    pub field tool: Tool;
    pub field args: List[Str];
    pub field input: List[os.Byte];
}
type Outcome {
    cases {
        case Denied;
        case Exited { pub field code: Int; pub field bytes: List[os.Byte]; }
    }
}
fn Reply(cmd: Command) -> Type { Outcome }
static Ticket = task.Ticket[Command, Reply];

fn launch(allowed: Bool, count: Ref[Int], cmd: Command) ~> Outcome {
    match (allowed, cmd.tool, cmd.args) {
        (Bool.True {}, Tool.Filter {}, List[Str].Empty {}) => {
            Ref.set(count, Ref.get(count) + 1);
            Outcome.Exited { code: 7, bytes: cmd.input }
        },
        _ => Outcome.Denied {},
    }
}

fn driver(allowed: Bool, count: Ref[Int]) ~> task.Driver[Command, Reply] {
    let pending = Ref.new[List[Ticket]]([]);
    let send = (t: Ticket) => Ref.set(pending, [t]);
    task.Driver[Command, Reply] {
        submit: send,
        submit_cleanup: send,
        poll: () => task.Poll[Command, Reply].Pending {},
        wait_any: () => match Ref.get(pending) {
            List[Ticket].Empty {} => task.Poll[Command, Reply].Pending {},
            List[Ticket].Item { value: let t, ... } => {
                Ref.set(pending, []);
                let value = launch(allowed, count, t.request);
                task.Poll[Command, Reply].Ready {
                    completed: task.Completed[Command, Reply] { ticket: t, reply: value },
                }
            },
        },
        cancel: t => {
            Ref.set(pending, []);
            task.CancelOutcome[Command, Reply, t.request].Cancelled {}
        },
    }
}

fn capture(cmd: Command) -> task.Task[Command, Reply, Outcome] {
    task.Task.request[Command, Reply](cmd)
}

fn run(d: task.Driver[Command, Reply], cmd: Command) ~> Outcome {
    task.run(d, capture(cmd))
}

fn score(out: Outcome) -> Int {
    match out {
        Outcome.Denied {} => 0,
        Outcome.Exited { code: let n, bytes: let bytes } =>
            List.inductor[os.Byte](_ => Int, n, (b, _, rest) => b.value + rest, bytes),
    }
}

static cmd = Command { tool: Tool.Filter {}, args: [], input: [0, 255] };
static plan = capture(cmd);
fn instances() ~> (: Int, : Int, : Int, : Int) {
    let count = Ref.new(0);
    let a = driver(true, count);
    let b = driver(false, count);
    let x = task.run(a, plan);
    let y = task.run(b, plan);
    let z = run(a, cmd);
    (score(x), score(y), score(z), Ref.get(count))
}

fn direct() ~> (: Int, : Int, : Int) {
    let count = Ref.new(0);
    let d = driver(true, count);
    let bad = Command { tool: Tool.Filter {}, args: ["--write"], input: [] };
    let raw = task.Task.request[Command, Reply](bad);
    let x = task.run(d, raw);
    let y = run(d, Command { tool: Tool.Other {}, args: [], input: [] });
    (score(x), score(y), Ref.get(count))
}
