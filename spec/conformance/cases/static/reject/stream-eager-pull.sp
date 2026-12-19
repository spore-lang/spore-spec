import task;

fn Reply(q: Int) -> Type { Int }
type Source {
    pub field pull: Int -> task.Task[Int, Reply, Int];
}
fn eager(counter: Ref[Int]) -> Source {
    Source { pull: state => {
        Ref.set(counter, state);
        task.Task.request[Int, Reply](state)
    } }
}
