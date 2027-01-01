import task;

fn guard() -> Int {
    1
}

fn positive_div(x: Int, y: Int, fallback: Int) -> Int {
    guard h: Int.is_nonzero(y) else {
        let refuted = h;
        return fallback;
    };
    x / y
}

fn sum_positive(pair: (: Option[Int], : Int)) -> Int {
    guard (Option[Int].Some { value: let n } = pair.0, n > 0) else {
        return 0;
    };
    n + pair.1
}

fn early_branches(flag: Bool, o: Option[Int]) -> Int {
    if flag {
        return 1;
    } else {
        ()
    };
    let n = match o {
        Option.None {} => return 0,
        Option.Some { value: let v } => v,
    };
    n + 1
}

fn unit_guard(ok: Bool) -> Unit {
    guard ok else {
        return;
    };
    ()
}

fn task_guard(t: task.Task[Int, _ => Int, Option[Int]]) -> task.Task[Int, _ => Int, Int] {
    task {
        guard Option[Int].Some { value: let n } = await t else {
            return 0;
        };
        n + await task.Task.done[Int, _ => Int, Int](1)
    }
}
