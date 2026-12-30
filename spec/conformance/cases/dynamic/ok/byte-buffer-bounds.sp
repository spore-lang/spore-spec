import numeric;

static huge = 340282366920938463463374607431768211456;

fn refused(length: Int) ~> Bool {
    match ByteBuffer.new(length) {
        Option.None {} => true,
        Option.Some { ... } => false,
    }
}

fn size(view: Option[List[Byte]]) -> Int {
    match view {
        Option.None {} => -1,
        Option.Some { value: let xs } => List.induct[Byte](_ => Int, 0, (_, _, n) => n + 1, xs),
    }
}

fn all(checks: List[Bool]) -> Bool {
    List.induct[Bool](_ => Bool, true, (ok, _, rest) => if ok { rest } else { false }, checks)
}

fn allocation() ~> Bool {
    match ByteBuffer.new(0) {
        Option.None {} => false,
        Option.Some { value: let b } => all([
            refused(-1), refused(huge), refused(-huge),
            ByteBuffer.length(b) == 0, ByteBuffer.write(b, 0, []),
            size(ByteBuffer.snapshot(b, 0, 0)) == 0
        ]),
    }
}

fn ranges() ~> Bool {
    match ByteBuffer.new(4) {
        Option.None {} => false,
        Option.Some { value: let b } => all([
            size(ByteBuffer.snapshot(b, 4, 0)) == 0,
            size(ByteBuffer.snapshot(b, 5, 0)) == -1,
            size(ByteBuffer.snapshot(b, 3, 2)) == -1,
            size(ByteBuffer.snapshot(b, -1, 1)) == -1,
            size(ByteBuffer.snapshot(b, 0, -1)) == -1,
            size(ByteBuffer.snapshot(b, huge, 0)) == -1,
            size(ByteBuffer.snapshot(b, 1, huge)) == -1,
            size(ByteBuffer.snapshot(b, 1, 18446744073709551615)) == -1
        ]),
    }
}

fn failed(ok: Bool) -> Bool { if ok { false } else { true } }

fn writes() ~> Int {
    match ByteBuffer.new(4) {
        Option.None {} => -1,
        Option.Some { value: let b } => {
            let valid = all([
                ByteBuffer.write_u32_le(b, 0, 0u32),
                ByteBuffer.write_u32_le(b, 0, 4294967295u32),
                ByteBuffer.write(b, 4, []),
                failed(ByteBuffer.write(b, 3, [1u8, 2u8])),
                failed(ByteBuffer.write(b, 5, [])),
                failed(ByteBuffer.write(b, -huge, [3u8])),
                failed(ByteBuffer.write(b, huge, [4u8])),
                failed(ByteBuffer.write_u32_le(b, 1, 0u32)),
                failed(ByteBuffer.write_u32_le(b, huge, 0u32)),
                failed(ByteBuffer.write_u32_le(b, -1, 0u32))
            ]);
            if valid {
                match ByteBuffer.snapshot(b, 0, 4) {
                    Option.None {} => -1,
                    Option.Some { value: let xs } =>
                        List.induct[Byte](_ => Int, 0, (x, _, n) => numeric.U8.to_int(x) + 256 * n, xs),
                }
            } else { -1 }
        },
    }
}
