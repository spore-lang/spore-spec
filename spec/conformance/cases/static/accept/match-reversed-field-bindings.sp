type Parcel {
    cases {
        Missing;
        Many { pub field mark: Int; pub field list: List[Int]; pub field ready: Bool; }
    }
}

fn output(p: Parcel) -> List[Int] {
    match p {
        Parcel.Many {
            ready: Bool.True {},
            list: List[Int].Item { rest: List[Int].Item { value: let z, ... }, value: let y },
            mark: let x,
        } => [x, y, z],
        _ => [],
    }
}

fn proof(x: Int, y: Int, z: Int) -> (
    output(Parcel.Many { mark: x, list: [y, z], ready: true }) ~= [x, y, z]
) { refl([x, y, z]) }
