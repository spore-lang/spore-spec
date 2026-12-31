type Parcel {
    cases {
        Missing;
        One { pub field value: Int; }
        Many { pub field list: List[Int]; pub field ready: Bool; }
    }
}

fn unpack(s: Parcel, fallback: Int) -> Int {
    match s {
        Parcel.Missing {} => fallback,
        Parcel.One { value: let v } => v,
        Parcel.Many { list: List[Int].Item { value: let y, ... }, ready: Bool.True {} } => y,
        Parcel.Many { ... } => fallback,
    }
}

fn test(b: Bool) -> Bool {
    match b {
        Bool.True {} => true,
        Bool.False {} => false,
    }
}

fn proof(x: Int, y: Int) -> (
    [
        unpack(Parcel.Many { list: [x], ready: true }, y),
        unpack(Parcel.Many { list: [], ready: test(false) }, y),
        unpack(Parcel.Many { list: [x], ready: test(false) }, y),
    ] ~= [x, y, y]
) {
    refl([x, y, y])
}
