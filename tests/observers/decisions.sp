import task;

# Sequential demonstration only. Requests and replies are numbers so we can
# see which values survive cleanup, without performing any file operations.
fn Reply(q: Int) -> Type { Int }
fn issue(n: Int) -> task.Task[Int, Reply, Int] {
    task.Task.request[Int, Reply](n)
}
fn ticket(n: Int) -> task.Ticket[Int, Reply] {
    task.Ticket[Int, Reply] { request: n, id: 7 }
}
fn completed(n: Int, answer: Int) -> task.Completed[Int, Reply] {
    task.Completed[Int, Reply] { ticket: ticket(n), reply: answer }
}
fn serial(answer: Int ~> task.Completed[Int, Reply]) ~> task.Driver[Int, Reply] {
    let pending = Ref.new(0);
    let send = (n: Int) => { Ref.set(pending, n); ticket(n) };
    task.Driver[Int, Reply] {
        submit: send,
        submit_cleanup: send,
        poll: () => task.Poll[Int, Reply].Pending {},
        wait_any: () => answer(Ref.get(pending)),
        cancel: t => task.CancelOutcome[Int, Reply, t.request].Cancelled {},
    }
}

# D1. Only one live submission at a time. Replaying the first completion
# violates the contract even though both public ticket fields still match.
fn two_reads(replay: Bool) ~> (: Int, : Int) {
    let first = Ref.new(true);
    let old = completed(1, 10);
    let driver = serial(n => if Ref.get(first) {
        Ref.set(first, false);
        old
    } else {
        if replay { old } else { completed(n, 20) }
    });
    task.run(driver, task {
        let a = await issue(1);
        let b = await issue(1);
        (a, b)
    })
}

# D3. Each digit is a completed operation. 1 opens, 2 reads and 5 closes.
# Observe the result only after task.run has returned to the caller.
fn recording(log: Ref[Int]) ~> task.Driver[Int, Reply] {
    serial(n => {
        Ref.set(log, Ref.get(log) * 10 + n);
        completed(n, n)
    })
}
fn observe[A: Type](work: task.Task[Int, Reply, A], expose: A -> Int) ~> (: Int, : Int) {
    let log = Ref.new(0);
    let result = task.run(recording(log), work);
    (Ref.get(log), expose(result))
}
fn scoped[A: Type](use: Int -> task.Task[Int, Reply, A]) -> task.Task[Int, Reply, A] {
    task.Task.with_resource[Int, Reply, A](
        1, use, h => task.Cleanup.request[Int, Reply](h + 4)
    )
}
fn content() ~> (: Int, : Int) {
    observe[Int](scoped[Int](h => issue(h + 1)), n => n)
}
fn handle() ~> (: Int, : Int) {
    observe[Int](scoped[Int](h => task.Task.done[Int, Reply, Int](h)), n => n)
}
fn captured() ~> (: Int, : Int) {
    let work = scoped[() -> Int](h => task.Task.done[Int, Reply, () -> Int](() => h));
    observe[() -> Int](work, f => f())
}

# D4. Execute both requests, or store an unexecuted task as data.
fn now() ~> (: Int, : Int) {
    observe[Int](task { let n = await issue(1); await issue(n + 1) }, n => n)
}
fn later() -> task.Task[Int, Reply, task.Task[Int, Reply, Int]] {
    task { issue(2) }
}
fn deferred() ~> (: Int, : Int) {
    let log = Ref.new(0);
    let driver = recording(log);
    let work = task.run(driver, later());
    let before = Ref.get(log);
    let result = task.run(driver, work);
    (before, result)
}

fn main() ~> (: (: Int, : Int), : (: Int, : Int), : (: Int, : Int),
               : (: Int, : Int), : (: Int, : Int), : (: Int, : Int), : (: Int, : Int)) {
    (two_reads(false), two_reads(true), content(), handle(), captured(), now(), deferred())
}
