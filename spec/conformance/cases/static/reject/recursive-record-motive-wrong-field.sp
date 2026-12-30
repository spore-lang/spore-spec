type Packet {
    cases {
        Missing;
        Batch {
            pub field left: Int;
            pub field backup: Int;
            pub field items: List[Int];
            pub field enabled: Bool;
        }
    }
}

fn forward(n: Nat, use: Int -> Int) -> (Int -> Int) {
    match n {
        Nat.Zero {} => use,
        Nat.Succ { previous: let k } => forward(k, x => use(x)),
    }
}

fn read(p: Packet, n: Nat) -> Int {
    match p {
        Packet.Batch {
            items: List[Int].Item { rest: List[Int].Item { value: let second, ... }, ... },
            left: let a,
            enabled: Bool.True {},
            ...
        } => forward(n, x => a)(second),
        Packet.Batch { backup: let other, ... } => other,
        Packet.Missing {} => 0,
    }
}

fn proof(p: Packet) -> (read(p, Nat.Zero {}) ~= read(p, Nat.Succ { previous: Nat.Zero {} })) {
    match p {
        Packet.Batch { items: List[Int].Empty {}, backup: let b, ... } => refl(b),
        Packet.Batch {
            backup: let b,
            items: List[Int].Item { rest: List[Int].Empty {}, ... },
            ...
        } => refl(b),
        Packet.Batch {
            enabled: Bool.False {},
            items: List[Int].Item { rest: List[Int].Item { ... }, ... },
            backup: let b,
            ...
        } => refl(b),
        Packet.Batch {
            enabled: Bool.True {},
            backup: let b,
            items: List[Int].Item { rest: List[Int].Item { value: let y, ... }, ... },
            left: let a,
        } => refl(b),
        Packet.Missing {} => refl(0),
    }
}
