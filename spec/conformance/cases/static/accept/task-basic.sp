import task;

type AppReq {
    cases {
        case Fetch { pub field url: Str; }
        case Open { pub field path: Str; }
        case Read { pub field fd: Int; }
        case Close { pub field fd: Int; }
        case Sleep { pub field ms: Int; }
    }
}

fn AppReply(req: AppReq) -> Type {
    match req {
        AppReq.Fetch { ... } => Str,
        AppReq.Open { ... } => Int,
        AppReq.Read { ... } => Str,
        AppReq.Close { ... } => Unit,
        AppReq.Sleep { ... } => Unit,
    }
}

fn fetch(url: Str) -> task.Task[AppReq, AppReply, Str] {
    task.Task.request[AppReq, AppReply](AppReq.Fetch { url: url })
}

fn sleep(ms: Int) -> task.Task[AppReq, AppReply, Unit] {
    task.Task.request[AppReq, AppReply](AppReq.Sleep { ms: ms })
}

fn read_scoped(path: Str) -> task.Task[AppReq, AppReply, Str] {
    task.Task.with_resource[AppReq, AppReply, Str](
        AppReq.Open { path: path },
        fd => task.Task.request[AppReq, AppReply](AppReq.Read { fd: fd }),
        fd => task.Cleanup.request[AppReq, AppReply](AppReq.Close { fd: fd }),
    )
}

fn dashboard(url: Str, path: Str) -> task.Task[AppReq, AppReply, Str] {
    task {
        let winner = await task.Task.race[AppReq, AppReply, Str, Unit](fetch(url), sleep(100));
        match winner {
            Either[Str, Unit].Left { value: let body } => body,
            Either[Str, Unit].Right { ... } => await read_scoped(path),
        }
    }
}

fn batch(urls: List[Str]) -> task.Task[AppReq, AppReply, List[Str]] {
    task.Task.all[AppReq, AppReply, Str](
        List.inductor[Str](
            _ => List[task.Task[AppReq, AppReply, Str]],
            [],
            (u, _, acc) => List[task.Task[AppReq, AppReply, Str]].Item { value: fetch(u), rest: acc },
            urls,
        ),
    )
}

static server: task.Machine[Int, Str, task.Task[AppReq, AppReply, Unit]] =
    task.Machine[Int, Str, task.Task[AppReq, AppReply, Unit]] {
        initial: 0,
        update: (count, url) => (
            count + 1,
            [task.Task.map[AppReq, AppReply, Str, Unit](fetch(url), _ => ())],
        ),
    };

fn run_once(driver: task.Driver[AppReq, AppReply]) ~> Str {
    task.run[AppReq, AppReply, Str](driver, dashboard("https://example", "/tmp/fallback"))
}

fn run_forever(
    driver: task.Driver[AppReq, AppReply],
    next_event: () ~> Str,
) ~> Unit {
    task.run_machine[AppReq, AppReply, Int, Str](driver, next_event, server)
}
