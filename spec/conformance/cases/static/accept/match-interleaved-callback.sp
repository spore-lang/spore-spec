type Entry {
    cases {
        Skip;
        Action {
            pub field seed: Int;
            pub field ready: Bool;
            pub field use: Int -> Int;
            pub field items: List[Int];
        }
    }
}

fn choose(e: Entry) -> List[Int] {
    match e {
        Entry.Action {
            use: let f,
            seed: let x,
            items: List[Int].Item { value: let y, ... },
            ready: Bool.True {},
        } => [f(x), y],
        _ => [],
    }
}

fn test(b: Bool) -> Bool {
    match b { Bool.False {} => false, Bool.True {} => true }
}

fn proof(x: Int, y: Int, z: Int) -> (
    [
        choose(Entry.Action { seed: x, ready: test(true), use: n => n, items: [y] }),
        choose(Entry.Action { seed: x, ready: test(true), use: n => z, items: [y] }),
        choose(Entry.Action { seed: x, ready: test(false), use: n => z, items: [] }),
    ] ~= [[x, y], [z, y], List[Int].Empty {}]
) {
    refl([[x, y], [z, y], List[Int].Empty {}])
}
