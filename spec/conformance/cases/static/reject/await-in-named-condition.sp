import task;
fn bad(t: task.Task[Unit, _ => Bool, Bool]) -> task.Task[Unit, _ => Bool, Int] {
    task {
        if h: await t { 1 } else { 0 }
    }
}
