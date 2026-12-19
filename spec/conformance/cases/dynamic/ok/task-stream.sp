import task;

## A pull either ends the stream or returns one element and the next cursor.
pub type@<w> Step[S: Type@<w>, A: Type@<w>] {
    cases {
        case End;
        case Yield { pub field value: A; pub field rest: S; }
    }
}

## A reusable plan. Copying it does not duplicate an underlying resource.
pub type@<u, v, w> Stream[R: Type@<u>, P: R -> Type@<v>, S: Type@<w>, A: Type@<w>] {
    pub field initial: S;
    pub field pull: S -> task.Task[R, P, Step[S, A]];
}

type@<w> Cursor[S: Type@<w>, B: Type@<w>] {
    pub field total: B;
    cases {
        case Open { pub field state: S; }
        case Finished;
    }
}

## Fold up to n elements. End stops all subsequent pulls, even with fuel left.
pub fn@<u, v, w> fold[R: Type@<u>, P: R -> Type@<v>, S: Type@<w>, A: Type@<w>, B: Type@<w>](
    source: Stream[R, P, S, A], n: Nat, initial: B, combine: (B, A) -> B,
) -> task.Task[R, P, B] {
    let start = Cursor[S, B].Open { total: initial, state: source.initial };
    let plan = Nat.inductor(
        _ => task.Task[R, P, Cursor[S, B]],
        task.Task.done[R, P, Cursor[S, B]](start),
        (_, previous) => task.Task.bind[R, P, Cursor[S, B], Cursor[S, B]](
            previous,
            cursor => match cursor {
                Cursor[S, B].Finished { ... } => task.Task.done[R, P, Cursor[S, B]](cursor),
                Cursor[S, B].Open { total: let acc, state: let s } =>
                    task.Task.map[R, P, Step[S, A], Cursor[S, B]](source.pull(s),
                        item => match item {
                            Step[S, A].End {} => Cursor[S, B].Finished { total: acc },
                            Step[S, A].Yield { value: let x, rest: let next } =>
                                Cursor[S, B].Open { total: combine(acc, x), state: next },
                        }
                    ),
            },
        ),
        n,
    );
    task.Task.map[R, P, Cursor[S, B], B](plan, cursor => cursor.total)
}

fn@<w> reverse[A: Type@<w>](xs: List[A], acc: List[A]) -> List[A] {
    match xs {
        List[A].Empty {} => acc,
        List[A].Item { value: let x, rest: let rest } =>
            reverse[A](rest, List[A].Item { value: x, rest: acc }),
    }
}

## Collect a prefix in source order without pulling the next element.
pub fn@<u, v, w> take[R: Type@<u>, P: R -> Type@<v>, S: Type@<w>, A: Type@<w>](
    source: Stream[R, P, S, A], n: Nat,
) -> task.Task[R, P, List[A]] {
    let plan = fold[R, P, S, A, List[A]](source, n, [], (acc, x) => List[A].Item { value: x, rest: acc });
    task.Task.map[R, P, List[A], List[A]](plan, xs => reverse[A](xs, []))
}

# A dependent protocol. Log open (1), pull (cursor), cancel (8) and close (9).
type Request {
    cases {
        case Open;
        case Read { pub field cursor: Int; }
        case Close;
    }
}
fn Reply(q: Request) -> Type {
    match q {
        Request.Open {} => Int,
        Request.Read { ... } => Step[Int, Int],
        Request.Close {} => Unit,
    }
}
fn respond(q: Request) -> Reply(q) {
    match q {
        Request.Open {} => 2,
        Request.Read { cursor: let i } => if i == 4 { Step[Int, Int].End {} } else {
            Step[Int, Int].Yield { value: i, rest: i + 1 }
        },
        Request.Close {} => (),
    }
}
static Ticket = task.Ticket[Request, Reply];
fn driver(log: Ref[Int]) ~> task.Driver[Request, Reply] {
    let waiting = Ref.new[List[Ticket]]([]);
    let send = (t: Ticket) => {
        let code = match t.request {
            Request.Open {} => 1,
            Request.Read { cursor: let i } => i,
            Request.Close {} => 9,
        };
        Ref.set(log, Ref.get(log) * 10 + code);
        Ref.set(waiting, [t])
    };
    task.Driver[Request, Reply] {
        submit: send,
        submit_cleanup: send,
        poll: () => task.Poll[Request, Reply].Pending {},
        wait_any: () => match Ref.get(waiting) {
            List[Ticket].Empty {} => task.Poll[Request, Reply].Pending {},
            List[Ticket].Item { value: let t, ... } => {
                Ref.set(waiting, []);
                task.Poll[Request, Reply].Ready {
                    completed: task.Completed[Request, Reply] { ticket: t, reply: respond(t.request) },
                }
            },
        },
        cancel: t => {
            Ref.set(log, Ref.get(log) * 10 + 8);
            Ref.set(waiting, []);
            task.CancelOutcome[Request, Reply, t.request].Cancelled {}
        },
    }
}

static Plan = task.Task[Request, Reply, List[Int]];
static zero = Nat.Zero {};
static one = Nat.Succ { previous: zero };
static two = Nat.Succ { previous: one };
static four = Nat.Succ { previous: Nat.Succ { previous: two } };

fn read(n: Nat, stop: Bool) -> Plan {
    task.Task.with_resource[Request, Reply, List[Int]](
        Request.Open {},
        start => {
            let source = Stream[Request, Reply, Int, Int] {
                initial: start,
                pull: i => task.Task.request[Request, Reply](Request.Read { cursor: i }),
            };
            let plan = take[Request, Reply, Int, Int](source, n);
            if stop {
                task.Task.map[Request, Reply, Either[List[Int], Unit], List[Int]](
                    task.Task.race[Request, Reply, List[Int], Unit](plan, task.Task.done[Request, Reply, Unit](())),
                    _ => []
                )
            } else { plan }
        },
        _ => task.Cleanup.request[Request, Reply](Request.Close {}),
    )
}

fn sample(n: Nat, stop: Bool) ~> (: Int, : Int) {
    let log = Ref.new(0);
    let xs = task.run(driver(log), read(n, stop));
    let value = List.inductor[Int](_ => Int, 0, (x, _, rest) => x + 10 * rest, xs);
    (value, Ref.get(log))
}
fn none() ~> (: Int, : Int) { sample(zero, false) }
fn limited() ~> (: Int, : Int) { sample(two, false) }
fn ended() ~> (: Int, : Int) { sample(four, false) }
fn cancelled() ~> (: Int, : Int) { sample(two, true) }
fn repeated() ~> Int {
    let log = Ref.new(0);
    let d = driver(log);
    let plan = read(one, false);
    let first = task.run(d, plan);
    let second = task.run(d, plan);
    Ref.get(log)
}
