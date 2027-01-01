import task;

cyclic type Node {
    pub field value: Int;
    pub field next: Node;
}

fn bad() -> task.Task[Int, _ => Int, Int] {
    task {
        rec {
            let x = await task.Task.request[Int, _ => Int](1);
            x
        }
    }
}
