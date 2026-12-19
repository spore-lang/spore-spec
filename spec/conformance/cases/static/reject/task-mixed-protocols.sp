import task;
fn Reply(q: Int) -> Type { Int }
fn Other(q: Bool) -> Type { Int }
static invalid = task.Task.race[Int, Reply, Int, Int](
    task.Task.request[Int, Reply](1),
    task.Task.request[Bool, Other](true),
);
