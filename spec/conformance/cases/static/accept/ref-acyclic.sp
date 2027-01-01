type Box {
    pub field value: Int;
    pub erased field proof: (x: Int) -> (x ~= x);
}

type Entry {
    pub field tags: List[Str];
}

fn accept_primitives(
    a: Ref[Int],
    b: Ref[List[Byte]],
    c: Ref[ByteBuffer],
    d: Ref[HostHandle],
    e: Ref[Option[Int]],
    f: Ref[Box],
    g: Ref[List[Entry]],
) -> Unit {
    ()
}

fn round_trip() ~> Int {
    let cell = Ref.new[Option[Int]](Option[Int].None {});
    Ref.set(cell, Option[Int].Some { value: 7 });
    match Ref.get(cell) {
        Option.None {} => 0,
        Option.Some { value: let n } => n,
    }
}
