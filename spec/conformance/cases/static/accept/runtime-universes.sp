import task;

static Cells: Type@<1> = Ref[Type@<0>];
fn@<u, v, w> task_type[Req: Type@<u>, Reply: Req -> Type@<v>, A: Type@<w>]()
    -> Type@<u \/ v \/ (w + 1)> {
    task.Task[Req, Reply, A]
}
