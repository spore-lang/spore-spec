import task;

type Ping {
    cases {
        case Ask;
        case Ready;
    }
}

fn PingReply(req: Ping) -> Type {
    match req {
        Ping.Ask {} => Int,
        Ping.Ready {} => Bool,
    }
}

fn ask() -> task.Task[Ping, PingReply, Int] {
    task.Task.request[Ping, PingReply](Ping.Ask {})
}

fn ready() -> task.Task[Ping, PingReply, Bool] {
    task.Task.request[Ping, PingReply](Ping.Ready {})
}

fn nested(delta: Int) -> task.Task[Ping, PingReply, Int] {
    let task = delta;
    task {
        let inner = task {
            let n = await ask();
            n + task
        };
        if await ready() {
            await inner
        } else {
            await ask() + await ask()
        }
    }
}
