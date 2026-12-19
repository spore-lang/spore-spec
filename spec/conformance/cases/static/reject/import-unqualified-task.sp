import task;

fn Reply(n: Int) -> Type { Int }

fn work() -> Task[Int, Reply, Int] {
    task.Task.request[Int, Reply](1)
}
