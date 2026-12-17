import task;
fn bad(t: task.Task[Unit, _ => Bool, Bool]) -> task.Task[Unit, _ => Bool, Int] {
    task {
        let x: Int when (await t) = 1;
        x.value
    }
}
