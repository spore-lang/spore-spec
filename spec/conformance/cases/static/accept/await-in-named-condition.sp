import task;
fn choose(t: task.Task[Unit, _ => Bool, Bool]) -> task.Task[Unit, _ => Bool, Int] {
    task {
        if h: await t { let proof = h; 1 } else { let denied = h; 0 }
    }
}
