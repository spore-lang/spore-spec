import task;
fn bad(t: task.Task[Unit, _ => Int, Int]) -> task.Task[Unit, _ => Int, Int] {
    task {
        fn inner() -> Int { await t }
        inner()
    }
}
