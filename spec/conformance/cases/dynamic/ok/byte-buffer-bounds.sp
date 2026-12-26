static huge = 340282366920938463463374607431768211456;

fn refused(length: Int) ~> Bool {
    match ByteBuffer.new(length) {
        Either.Left { ... } => true,
        Either.Right { ... } => false,
    }
}

fn size(view: Either[Unit, List[Byte]]) -> Int {
    match view {
        Either.Left { ... } => -1,
        Either.Right { value: let xs } => List.induct[Byte](_ => Int, 0, (_, _, n) => n + 1, xs),
    }
}

fn all(checks: List[Bool]) -> Bool {
    List.induct[Bool](_ => Bool, true, (ok, _, rest) => if ok { rest } else { false }, checks)
}

fn allocation() ~> Bool {
    match ByteBuffer.new(0) {
        Either.Left { ... } => false,
        Either.Right { value: let b } => all([
            refused(-1), refused(huge), refused(-huge),
            ByteBuffer.length(b) == 0, ByteBuffer.write(b, 0, []),
            size(ByteBuffer.snapshot(b, 0, 0)) == 0
        ]),
    }
}

fn ranges() ~> Bool {
    match ByteBuffer.new(4) {
        Either.Left { ... } => false,
        Either.Right { value: let b } => all([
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
        Either.Left { ... } => -1,
        Either.Right { value: let b } => {
            let valid = all([
                ByteBuffer.write_u32_le(b, 0, 0),
                ByteBuffer.write_u32_le(b, 0, 4294967295),
                ByteBuffer.write(b, 4, []),
                failed(ByteBuffer.write(b, 3, [1, 2])),
                failed(ByteBuffer.write(b, 5, [])),
                failed(ByteBuffer.write(b, -huge, [3])),
                failed(ByteBuffer.write(b, huge, [4])),
                failed(ByteBuffer.write_u32_le(b, 1, 0)),
                failed(ByteBuffer.write_u32_le(b, huge, 0)),
                failed(ByteBuffer.write_u32_le(b, 0, -2)),
                failed(ByteBuffer.write_u32_le(b, 0, 4294967296)),
                failed(ByteBuffer.write_u32_le(b, 0, huge))
            ]);
            if valid {
                match ByteBuffer.snapshot(b, 0, 4) {
                    Either.Left { ... } => -1,
                    Either.Right { value: let xs } =>
                        List.induct[Byte](_ => Int, 0, (x, _, n) => x.value + 256 * n, xs),
                }
            } else { -1 }
        },
    }
}
