import task;
fn bad(t: task.Task[Unit, _ => Type, Type]) -> task.Task[Unit, _ => Type, Int] {
    task {
        let x: await t = 1;
        1
    }
}
