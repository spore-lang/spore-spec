import task;
fn bad(t: task.Task[Unit, _ => Int, Int]) -> Int { await t }
