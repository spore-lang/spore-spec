type Batch {
    cases {
        Missing;
        Ready { pub field items: List[Int]; pub field enabled: Bool; }
    }
}

fn result(b: Batch) -> Int {
    match b {
        Batch.Ready { items: List[Int].Item { ... }, enabled: Bool.True {} } => 1,
        _ => 2,
    }
}

fn proof(b: Batch) -> (result(b) ~= result(b)) {
    match b {
        Batch.Missing {} => refl(2),
        Batch.Ready { enabled: Bool.False {}, ... } => refl(2),
        Batch.Ready { items: List[Int].Empty {}, enabled: Bool.True {} } => refl(2),
        Batch.Ready { enabled: Bool.True {}, items: List[Int].Item { ... } } => refl(1),
    }
}
