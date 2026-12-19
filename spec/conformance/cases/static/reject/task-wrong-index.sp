import task;
fn Reply(q: Bool) -> Type {
    match q { Bool.True {} => Int, Bool.False {} => Bool }
}
fn bad(t: task.Ticket[Bool, Reply]) -> task.Completed[Bool, Reply] {
    task.Completed[Bool, Reply] { ticket: t, reply: false }
}
