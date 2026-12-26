import task;

fn Reply(n: Int) -> Type { Int }
fn ask(n: Int) -> task.Task[Int, Reply, Int] { task.Task.request[Int, Reply](n) }

# Each task below has at most one outstanding request.
fn trace(job: task.Task[Int, Reply, Int]) ~> Int {
    let log = Ref.new(0);
    let pending = Ref.new[task.Poll[Int, Reply]](task.Poll[Int, Reply].Pending {});
    let send = (t: task.Ticket[Int, Reply]) => {
        Ref.set(log, Ref.get(log) * 10 + t.request);
        Ref.set(pending, task.Poll[Int, Reply].Ready {
            completed: task.Completed[Int, Reply] { ticket: t, reply: t.request },
        })
    };
    let driver = task.Driver[Int, Reply] {
        submit: send,
        submit_cleanup: send,
        poll: () => Ref.get(pending),
        wait_any: () => Ref.get(pending),
        cancel: t => task.CancelOutcome[Int, Reply, t.request].Cancelled {},
    };
    let _ = task.run(driver, job);
    Ref.get(log)
}

fn fallback() ~> Int {
    trace(task {
        match (await ask(1), await ask(2)) {
            (2, _) => 0,
            _ => await ask(3),
        }
    })
}

fn retry() ~> Int {
    trace(task {
        match (await ask(1), await ask(2)) {
            (2, _) => 0,
            (1, let n) => n,
            _ => await ask(3),
        }
    })
}

fn guard() ~> Int {
    trace(task {
        if h: (2 = await ask(1), 2 = await ask(2)) { 0 } else { let refute = h; await ask(3) }
    })
}
