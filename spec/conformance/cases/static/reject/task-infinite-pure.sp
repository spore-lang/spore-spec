import task;

fn serve() -> task.Task[Unit, _ => Unit, Unit] {
    task {
        await task.Task.request[Unit, _ => Unit](());
        await serve()
    }
}
