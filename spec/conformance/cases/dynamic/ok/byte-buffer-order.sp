import numeric;

fn target(trace: Ref[Int], b: ByteBuffer) ~> ByteBuffer {
    Ref.set(trace, 10 * Ref.get(trace) + 1);
    b
}

fn offset(trace: Ref[Int]) ~> Int {
    Ref.set(trace, 10 * Ref.get(trace) + 2);
    -1
}

fn source(trace: Ref[Int], b: ByteBuffer) ~> List[Byte] {
    Ref.set(trace, 10 * Ref.get(trace) + 3);
    let _ = ByteBuffer.write(b, 0, [42u8]);
    [99u8]
}

fn order() ~> (: Int, : Bool, : Int) {
    match ByteBuffer.new(1) {
        Option.None {} => (0, false, -1),
        Option.Some { value: let b } => {
            let trace = Ref.new(0);
            let ok = ByteBuffer.write(target(trace, b), offset(trace), source(trace, b));
            let first = match ByteBuffer.snapshot(b, 0, 1) {
                Option.Some { value: List.Item { value: let x, ... } } => numeric.U8.to_int(x),
                _ => -1,
            };
            (Ref.get(trace), ok, first)
        },
    }
}
