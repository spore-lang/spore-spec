import task;

type DemoReq {
    cases {
        case Read { pub field key: Int; }
        case Close { pub field key: Int; }
    }
}

fn DemoReply(req: DemoReq) -> Type {
    match req {
        DemoReq.Read { ... } => Int,
        DemoReq.Close { ... } => Unit,
    }
}

fn first_tag[A: Type](t: task.Task[DemoReq, DemoReply, A]) -> Int {
    match t {
        task.Task[DemoReq, DemoReply, A].Done { ... } => 1,
        task.Task[DemoReq, DemoReply, A].Suspend { ... } => 2,
        task.Task[DemoReq, DemoReply, A].Bracket { ... } => 3,
        task.Task[DemoReq, DemoReply, A].Race { ... } => 4,
        task.Task[DemoReq, DemoReply, A].All { ... } => 5,
    }
}

fn cleanup_len(c: task.Cleanup[DemoReq, DemoReply]) -> Int {
    match c {
        task.Cleanup[DemoReq, DemoReply].Done {} => 0,
        task.Cleanup[DemoReq, DemoReply].Step { request: let r, next: let k } =>
            match r {
                DemoReq.Read { ... } => 1 + cleanup_len(k(0)),
                DemoReq.Close { ... } => 1 + cleanup_len(k(())),
            },
    }
}

static mapped: Int = match task.Task.map[DemoReq, DemoReply, Int, Int](
    task.Task.done[DemoReq, DemoReply, Int](20),
    x => x + 1,
) {
    task.Task[DemoReq, DemoReply, Int].Done { value: let n } => n,
    _ => 0,
};

static chained: Int = first_tag[Int](
    task.Task.bind[DemoReq, DemoReply, Int, Int](
        task.Task.request[DemoReq, DemoReply](DemoReq.Read { key: 1 }),
        x => task.Task.done[DemoReq, DemoReply, Int](x + 1),
    ),
);

static scoped: Int = first_tag[Int](
    task.Task.with_resource[DemoReq, DemoReply, Int](
        DemoReq.Read { key: 1 },
        fd => task.Task.done[DemoReq, DemoReply, Int](fd),
        fd => task.Cleanup.request[DemoReq, DemoReply](DemoReq.Close { key: fd }),
    ),
);

static raced: Int = first_tag[Either[Int, Int]](
    task.Task.race[DemoReq, DemoReply, Int, Int](
        task.Task.done[DemoReq, DemoReply, Int](1),
        task.Task.done[DemoReq, DemoReply, Int](2),
    ),
);

static all_items: Int = first_tag[List[Int]](
    task.Task.all[DemoReq, DemoReply, Int]([
        task.Task.done[DemoReq, DemoReply, Int](1),
        task.Task.done[DemoReq, DemoReply, Int](2),
    ]),
);

static sequenced: Int = match task.Task.sequence[DemoReq, DemoReply, Int]([
    task.Task.done[DemoReq, DemoReply, Int](10),
    task.Task.done[DemoReq, DemoReply, Int](20),
]) {
    task.Task[DemoReq, DemoReply, List[Int]].Done { value: let xs } =>
        List.inductor[Int](_ => Int, 0, (x, _, acc) => x + acc, xs),
    _ => 0,
};

static cleanup_seq: Int = cleanup_len(
    task.Cleanup.then[DemoReq, DemoReply](
        task.Cleanup.request[DemoReq, DemoReply](DemoReq.Close { key: 1 }),
        task.Cleanup.request[DemoReq, DemoReply](DemoReq.Close { key: 2 }),
    ),
);

static counter: task.Machine[Int, Int, Unit] = task.Machine[Int, Int, Unit] {
    initial: 10,
    update: (state, delta) => (state + delta, []),
};

static machine_state: Int = task.Machine.simulate[Int, Int, Unit](counter, [1, 2, 3]);
