fn same_bytes(xs: List[Byte], ys: List[Byte]) -> Bool {
    match (xs, ys) {
        (List.Empty {}, List.Empty {}) => true,
        (List.Item { value: let x, rest: let more }, List.Item { value: let y, rest: let tail }) =>
            if x.value == y.value { same_bytes(more, tail) } else { false },
        _ => false,
    }
}

fn contains(view: Either[Unit, List[Byte]], expected: List[Byte]) -> Bool {
    match view {
        Either.Left { ... } => false,
        Either.Right { value: let xs } => same_bytes(xs, expected),
    }
}

fn shared() ~> Bool {
    match (ByteBuffer.new(6), ByteBuffer.new(6)) {
        (Either.Right { value: let b }, Either.Right { value: let other }) => {
            let alias = b;
            let put = (n: Int) => ByteBuffer.write_u32_le(alias, 1, n);
            let before = ByteBuffer.snapshot(b, 0, 6);
            let stored = put(16909060);
            let full = ByteBuffer.snapshot(b, 0, 6);
            let part = ByteBuffer.snapshot(alias, 1, 3);
            let copied = match part {
                Either.Right { value: let xs } => ByteBuffer.write(b, 2, xs),
                Either.Left { ... } => false,
            };
            let after = ByteBuffer.snapshot(alias, 0, 6);
            let untouched = ByteBuffer.snapshot(other, 0, 6);
            let length = ByteBuffer.length(b);
            if stored, copied, length == 6,
               contains(before, [0, 0, 0, 0, 0, 0]),
               contains(full, [0, 4, 3, 2, 1, 0]),
               contains(part, [4, 3, 2]),
               contains(after, [0, 4, 4, 3, 2, 0]),
               contains(untouched, [0, 0, 0, 0, 0, 0]) { true } else { false }
        },
        _ => false,
    }
}

# A list constructor can put a new prefix in front of a snapshot's tail.
fn replace_head() ~> Bool {
    match ByteBuffer.new(4) {
        Either.Left { ... } => false,
        Either.Right { value: let b } => {
            let stored = ByteBuffer.write(b, 0, [1, 2, 3, 4]);
            let original = ByteBuffer.snapshot(b, 0, 4);
            match original {
                Either.Right { value: List.Item { rest: let tail, ... } } => {
                    let xs = List[Byte].Item { value: 255, rest: tail };
                    let overflow = ByteBuffer.write(b, 1, xs);
                    let unchanged = ByteBuffer.snapshot(b, 0, 4);
                    let copied = ByteBuffer.write(b, 0, xs);
                    let updated = ByteBuffer.snapshot(b, 0, 4);
                    if stored, Bool.False {} = overflow, copied,
                       contains(original, [1, 2, 3, 4]),
                       contains(unchanged, [1, 2, 3, 4]),
                       contains(updated, [255, 2, 3, 4]) { true } else { false }
                },
                _ => false,
            }
        },
    }
}
