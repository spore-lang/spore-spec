import task;

fn safe_div(x: Int, y: Int, fallback: Int) -> Int {
    guard Int.is_nonzero(y) else {
        return fallback;
    };
    x / y
}

fn named_guard(x: Option[Int], y: Int) -> Int {
    guard h: Option[Int].Some { value: let n } = x, Int.is_nonzero(y) else {
        let _ = h;
        return 0;
    };
    n / y
}

fn named_evidence(x: Int, y: Int) -> Int {
    guard h: Int.is_nonzero(y) else {
        let refuted: when (Int.is_nonzero(y)) -> Empty = h;
        return 0;
    };
    let proof: when (Int.is_nonzero(y)) = h;
    x / y
}

fn early_if(x: Int) -> Int {
    if 0 = x {
        return 0;
    } else {
        ()
    };
    10 / x
}

fn early_match(o: Option[Int]) -> Int {
    let n = match o {
        Option.None {} => return 0,
        Option.Some { value: let v } => v,
    };
    n + 1
}

fn unit_return(flag: Bool) -> Unit {
    guard flag else {
        return;
    };
    ()
}

fn lambda_return() -> Int {
    let f = (x: Int) => {
        if x < 0 {
            return 0;
        } else {
            ()
        };
        x + 1
    };
    f(3)
}

fn guard() -> Int {
    7
}

fn call_contextual() -> Int {
    guard()
}

fn task_guard(
    t: task.Task[Int, _ => Int, Option[Int]],
) -> task.Task[Int, _ => Int, Int] {
    task {
        guard Option[Int].Some { value: let n } = await t else {
            return 0;
        };
        n + await task.Task.done[Int, _ => Int, Int](1)
    }
}

static div_eq: (safe_div(6, 2, 0) ~= 3) = refl(3);
static if_eq: (early_if(2) ~= 5) = refl(5);
