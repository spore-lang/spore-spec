type Parcel {
    cases {
        Missing;
        Many { pub field mark: Int; pub field list: List[Int]; pub field ready: Bool; }
    }
}

module nested {
    fn flag(b: Bool) -> Bool { b }
    open fn pick(p: Parcel) -> Int {
        match p {
            Parcel.Many { ready: Bool.True {}, list: List[Int].Item { value: let y, ... }, ... } => y,
            _ => 0,
        }
    }
    pub open fn through(x: Int) -> Int {
        pick(Parcel.Many { mark: x, list: [x], ready: flag(true) })
    }
}

fn proof(x: Int) -> (nested.through(x) ~= nested.through(x)) {
    refl(nested.through(x))
}
