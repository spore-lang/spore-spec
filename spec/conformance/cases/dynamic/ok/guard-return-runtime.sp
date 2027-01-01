import task;

fn safe_div(x: Int, y: Int, fallback: Int) -> Int {
    guard Int.is_nonzero(y) else {
        return fallback;
    };
    x / y
}

fn early_match(o: Option[Int]) -> Int {
    let n = match o {
        Option.None {} => return 10,
        Option.Some { value: let v } => v,
    };
    n + 1
}

fn step(log: Ref[Int], y: Int) ~> Int {
    Ref.set(log, Ref.get(log) * 10 + 1);
    guard Int.is_nonzero(y) else {
        return 0;
    };
    Ref.set(log, Ref.get(log) * 10 + 2);
    10 / y
}

fn Reply(q: Int) -> Type {
    Option[Int]
}

fn eval_task(reply: Option[Int]) ~> Int {
    let sent = Ref.new[task.Poll[Int, Reply]](task.Poll[Int, Reply].Pending {});
    let driver = task.Driver[Int, Reply] {
        submit: t => Ref.set(sent, task.Poll[Int, Reply].Ready {
            completed: task.Completed[Int, Reply] { ticket: t, reply: reply },
        }),
        submit_cleanup: _ => (),
        poll: () => Ref.get(sent),
        wait_any: () => Ref.get(sent),
        cancel: t => task.CancelOutcome[Int, Reply, t.request].Cancelled {},
    };
    task.run(driver, task {
        guard Option[Int].Some { value: let n } = await task.Task.request[Int, Reply](0) else {
            return 7;
        };
        n * 2
    })
}

fn run_trace(y: Int) ~> Int {
    let log = Ref.new(0);
    let _ = step(log, y);
    Ref.get(log)
}

static div_ok = safe_div(6, 2, 99);
static div_zero = safe_div(6, 0, 99);
static match_hit = early_match(Option[Int].Some { value: 4 });
static match_early = early_match(Option[Int].None {});

fn trace_hit() ~> Int {
    run_trace(2)
}

fn trace_early() ~> Int {
    run_trace(0)
}

fn task_hit() ~> Int {
    eval_task(Option[Int].Some { value: 5 })
}

fn task_early() ~> Int {
    eval_task(Option[Int].None {})
}
