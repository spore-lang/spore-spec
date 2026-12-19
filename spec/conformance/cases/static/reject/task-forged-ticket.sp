import task;
fn Reply(q: Int) -> Type { Int }
fn forge() -> task.Ticket[Int, Reply] {
    task.Ticket[Int, Reply] { request: 1, id: 7 }
}
