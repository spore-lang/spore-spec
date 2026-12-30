import numeric;

fn same_bytes(xs: List[Byte], ys: List[Byte]) -> Bool {
    match (xs, ys) {
        (List.Empty {}, List.Empty {}) => true,
        (List.Item { value: let x, rest: let more }, List.Item { value: let y, rest: let tail }) =>
            if numeric.U8.same(x, y) { same_bytes(more, tail) } else { false },
        _ => false,
    }
}

fn contains(view: Option[List[Byte]], expected: List[Byte]) -> Bool {
    match view {
        Option.None {} => false,
        Option.Some { value: let xs } => same_bytes(xs, expected),
    }
}

fn shared() ~> Bool {
    match (ByteBuffer.new(6), ByteBuffer.new(6)) {
        (Option.Some { value: let b }, Option.Some { value: let other }) => {
            let alias = b;
            let put = (n: numeric.U32) => ByteBuffer.write_u32_le(alias, 1, n);
            let before = ByteBuffer.snapshot(b, 0, 6);
            let stored = put(16909060u32);
            let full = ByteBuffer.snapshot(b, 0, 6);
            let part = ByteBuffer.snapshot(alias, 1, 3);
            let copied = match part {
                Option.Some { value: let xs } => ByteBuffer.write(b, 2, xs),
                Option.None {} => false,
            };
            let after = ByteBuffer.snapshot(alias, 0, 6);
            let untouched = ByteBuffer.snapshot(other, 0, 6);
            let length = ByteBuffer.length(b);
            if stored, copied, length == 6,
               contains(before, [0u8, 0u8, 0u8, 0u8, 0u8, 0u8]),
               contains(full, [0u8, 4u8, 3u8, 2u8, 1u8, 0u8]),
               contains(part, [4u8, 3u8, 2u8]),
               contains(after, [0u8, 4u8, 4u8, 3u8, 2u8, 0u8]),
               contains(untouched, [0u8, 0u8, 0u8, 0u8, 0u8, 0u8]) { true } else { false }
        },
        _ => false,
    }
}

# A list constructor can put a new prefix in front of a snapshot's tail.
fn replace_head() ~> Bool {
    match ByteBuffer.new(4) {
        Option.None {} => false,
        Option.Some { value: let b } => {
            let stored = ByteBuffer.write(b, 0, [1u8, 2u8, 3u8, 4u8]);
            let original = ByteBuffer.snapshot(b, 0, 4);
            match original {
                Option.Some { value: List.Item { rest: let tail, ... } } => {
                    let xs = List[Byte].Item { value: 255u8, rest: tail };
                    let overflow = ByteBuffer.write(b, 1, xs);
                    let unchanged = ByteBuffer.snapshot(b, 0, 4);
                    let copied = ByteBuffer.write(b, 0, xs);
                    let updated = ByteBuffer.snapshot(b, 0, 4);
                    if stored, Bool.False {} = overflow, copied,
                       contains(original, [1u8, 2u8, 3u8, 4u8]),
                       contains(unchanged, [1u8, 2u8, 3u8, 4u8]),
                       contains(updated, [255u8, 2u8, 3u8, 4u8]) { true } else { false }
                },
                _ => false,
            }
        },
    }
}
