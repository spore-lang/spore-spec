import task;

fn Reply(code: Int) -> Type { Int }
fn issue(code: Int) -> task.Task[Int, Reply, Int] {
    task.Task.request[Int, Reply](code)
}

# One outstanding request at a time. Keep the ticket issued by the executor.
fn sequential(log: Ref[Int]) ~> task.Driver[Int, Reply] {
    let pending = Ref.new[task.Poll[Int, Reply]](task.Poll[Int, Reply].Pending {});
    let send = (t: task.Ticket[Int, Reply]) => {
        Ref.set(log, Ref.get(log) * 10 + t.request);
        Ref.set(pending, task.Poll[Int, Reply].Ready {
            completed: task.Completed[Int, Reply] { ticket: t, reply: t.request },
        })
    };
    task.Driver[Int, Reply] {
        submit: send,
        submit_cleanup: send,
        poll: () => Ref.get(pending),
        wait_any: () => Ref.get(pending),
        cancel: t => task.CancelOutcome[Int, Reply, t.request].Cancelled {},
    }
}

static Job = task.Task[Int, Reply, Int];
fn read_then_plan() -> task.Task[Int, Reply, Job] {
    task.Task.with_resource[Int, Reply, Job](
        1,
        h => task.Task.request_then[Int, Reply, Job](
            h + 1, n => task.Task.done[Int, Reply, Job](issue(n + 1))
        ),
        h => task.Cleanup.request[Int, Reply](h + 4),
    )
}
fn stages() ~> (: Int, : Int, : Int) {
    let log = Ref.new(0);
    let driver = sequential(log);
    let job = task.run(driver, read_then_plan());
    let before = Ref.get(log);
    let n = task.run(driver, job);
    (before, Ref.get(log), n)
}

fn plan() ~> Int {
    let result = stages();
    if result.0 == 125, result.1 == 1253 { result.2 } else { 0 }
}
