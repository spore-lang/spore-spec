import task;

fn Reply(n: Int) -> Type { Int }
fn ask(n: Int) -> task.Task[Int, Reply, Int] { task.Task.request[Int, Reply](n) }
fn ticket(n: Int) -> task.Ticket[Int, Reply] {
    task.Ticket[Int, Reply] { request: n, id: n }
}

# Each task below has at most one outstanding request.
fn trace(job: task.Task[Int, Reply, Int]) ~> Int {
    let log = Ref.new(0);
    let current = Ref.new(0);
    let driver = task.Driver[Int, Reply] {
        submit: n => {
            Ref.set(log, Ref.get(log) * 10 + n);
            Ref.set(current, n);
            ticket(n)
        },
        submit_cleanup: ticket,
        poll: () => task.Poll[Int, Reply].Pending {},
        wait_any: () => {
            let n = Ref.get(current);
            task.Completed[Int, Reply] { ticket: ticket(n), reply: n }
        },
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
        if (2 = await ask(1), 2 = await ask(2)) { 0 } else { await ask(3) }
    })
}
