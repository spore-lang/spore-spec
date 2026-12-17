import task;
fn bad(t: task.Task[Unit, _ => Int, Int]) -> task.Task[Unit, _ => Int, Int] {
    task {
        let f = (x: Int) => x + await t;
        f(1)
    }
}
