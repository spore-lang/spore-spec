import task;
fn Reply(q: Int) -> Type { Int }
static Job = task.Task[Int, Reply, Int];
fn issue(n: Int) -> Job { task.Task.request[Int, Reply](n) }
fn planned() -> task.Task[Int, Reply, Job] { task { let n = await issue(1); issue(n + 1) } }
