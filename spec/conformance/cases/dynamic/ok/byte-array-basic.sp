import numeric;

static huge = 340282366920938463463374607431768211456;

fn all(checks: List[Bool]) -> Bool {
    List.induct[Bool](_ => Bool, true, (ok, _, rest) => if ok { rest } else { false }, checks)
}

fn is_none_arr(o: Option[ByteArray]) -> Bool {
    match o { Option.None {} => true, Option.Some { ... } => false }
}

fn is_none_byte(o: Option[Byte]) -> Bool {
    match o { Option.None {} => true, Option.Some { ... } => false }
}

fn is_none_bytes(o: Option[List[Byte]]) -> Bool {
    match o { Option.None {} => true, Option.Some { ... } => false }
}

fn same_list(xs: List[Byte], ys: List[Byte]) -> Bool {
    match (xs, ys) {
        (List.Empty {}, List.Empty {}) => true,
        (List.Item { value: let x, rest: let xt }, List.Item { value: let y, rest: let yt }) =>
            if numeric.U8.same(x, y) { same_list(xt, yt) } else { false },
        _ => false,
    }
}

fn has_bytes(o: Option[List[Byte]], expected: List[Byte]) -> Bool {
    match o {
        Option.Some { value: let xs } => same_list(xs, expected),
        Option.None {} => false,
    }
}

fn byte_is(o: Option[Byte], expected: Byte) -> Bool {
    match o {
        Option.Some { value: let b } => numeric.U8.same(b, expected),
        Option.None {} => false,
    }
}

fn allocation() -> Bool {
    match ByteArray.new(0) {
        Option.None {} => false,
        Option.Some { value: let empty } => all([
            is_none_arr(ByteArray.new(-1)),
            is_none_arr(ByteArray.new(huge)),
            is_none_arr(ByteArray.new(-huge)),
            ByteArray.length(empty) == 0,
            match ByteArray.write(empty, 0, []) {
                Option.Some { value: let b } => ByteArray.same(b, ByteArray.from_list([])),
                Option.None {} => false,
            },
            has_bytes(ByteArray.slice(empty, 0, 0), [])
        ]),
    }
}

fn value_semantics() -> Bool {
    match ByteArray.new(4) {
        Option.None {} => false,
        Option.Some { value: let zero } => {
            let init = ByteArray.from_list([1u8, 2u8, 3u8, 4u8]);
            match (ByteArray.set(init, 1, 20u8), ByteArray.write(init, 2, [30u8, 40u8])) {
                (Option.Some { value: let s }, Option.Some { value: let w }) => {
                    let appended = ByteArray.append(ByteArray.push(init, 5u8), ByteArray.from_list([6u8]));
                    let part = ByteArray.slice(w, 1, 2);
                    let overlap = match part {
                        Option.Some { value: let xs } => ByteArray.write(w, 0, xs),
                        Option.None {} => Option[ByteArray].None {},
                    };
                    all([
                        ByteArray.same(zero, ByteArray.from_list([0u8, 0u8, 0u8, 0u8])),
                        same_list(ByteArray.to_list(init), [1u8, 2u8, 3u8, 4u8]),
                        same_list(ByteArray.to_list(s), [1u8, 20u8, 3u8, 4u8]),
                        same_list(ByteArray.to_list(w), [1u8, 2u8, 30u8, 40u8]),
                        same_list(ByteArray.to_list(appended), [1u8, 2u8, 3u8, 4u8, 5u8, 6u8]),
                        match overlap {
                            Option.Some { value: let ov } => same_list(ByteArray.to_list(ov), [2u8, 30u8, 30u8, 40u8]),
                            Option.None {} => false,
                        },
                        byte_is(ByteArray.get(w, 3), 40u8),
                        is_none_byte(ByteArray.get(w, -1)),
                        is_none_byte(ByteArray.get(w, 4)),
                        is_none_arr(ByteArray.set(w, -1, 0u8)),
                        is_none_arr(ByteArray.set(w, 4, 0u8)),
                        is_none_arr(ByteArray.write(w, 3, [1u8, 2u8])),
                        is_none_bytes(ByteArray.slice(w, 3, 2)),
                        is_none_bytes(ByteArray.slice(w, -1, 1)),
                        is_none_bytes(ByteArray.slice(w, 0, -1)),
                        is_none_bytes(ByteArray.slice(w, huge, 0)),
                        is_none_bytes(ByteArray.slice(w, 1, 18446744073709551615)),
                        has_bytes(ByteArray.slice(w, 4, 0), [])
                    ])
                },
                _ => false,
            }
        },
    }
}
