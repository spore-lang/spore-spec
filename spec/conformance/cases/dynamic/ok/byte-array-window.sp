import bytes;
import numeric;

fn outside[A: Type](value: Option[A]) -> Bool {
    match value { Option.None {} => true, _ => false }
}

fn or_empty(o: Option[ByteArray]) -> ByteArray {
    match o {
        Option.Some { value: let b } => b,
        Option.None {} => ByteArray.from_list([]),
    }
}

fn window() -> Bool {
    let data = ByteArray.from_list([90u8, 1u8, 2u8, 3u8, 4u8, 91u8]);
    let block = or_empty(ByteArray.slice(data, 1, 4));
    let part = or_empty(ByteArray.slice(block, 1, 2));
    if Option.Some { value: let last } = ByteArray.slice(part, 2, 0) {
        if ByteArray.length(part) == 2,
        ByteArray.length(last) == 0,
        outside[Byte](ByteArray.get(part, 2)),
        outside[ByteArray](ByteArray.slice(part, 1, 2)),
        outside[ByteArray](ByteArray.slice(part, 3, 0)),
        outside[ByteArray](ByteArray.write(part, 1, part)),
        outside[ByteArray](ByteArray.set(part, 2, 0u8)),
        outside[numeric.U16](bytes.read_u16_le(part, 1)),
        outside[numeric.U16](bytes.read_u16_be(part, -1)),
        outside[numeric.U16](bytes.read_u16_be(part, 18446744073709551616)),
        outside[ByteArray](bytes.write_u16_be(part, 18446744073709551615, 0u16)),
        outside[numeric.F32](bytes.read_f32_be(part, 0)),
        outside[ByteArray](bytes.write_u16_le(part, 1, 0u16)),
        outside[ByteArray](bytes.write_f32_be(part, 0, numeric.F32.from_bits(0u32))),
        ByteArray.same(or_empty(ByteArray.write(part, 2, last)), part),
        ByteArray.same(ByteArray.compact(part), ByteArray.from_list([2u8, 3u8])),
        ByteArray.same(ByteArray.push(part, 0u8), ByteArray.from_list([2u8, 3u8, 0u8])),
        ByteArray.same(ByteArray.append(part, part), ByteArray.from_list([2u8, 3u8, 2u8, 3u8])) {
            true
        } else { false }
    } else { false }
}

fn snapshot() -> Bool {
    let data = ByteArray.from_list([90u8, 1u8, 2u8, 3u8, 4u8, 91u8]);
    let block = or_empty(ByteArray.slice(data, 1, 4));
    let saved = ByteArray.to_list(block);
    let read = bytes.read_u32_le;
    let write = bytes.write_u16_be;
    let source = or_empty(ByteArray.slice(block, 0, 3));
    let shifted = or_empty(ByteArray.write(block, 1, source));
    let updated = or_empty(write(shifted, 1, 0xabcdu16));
    if Option.Some { value: 0x03cdab01u32 } = read(updated, 0),
    ByteArray.same(shifted, ByteArray.from_list([1u8, 1u8, 2u8, 3u8])),
    ByteArray.same(source, ByteArray.from_list([1u8, 2u8, 3u8])),
    ByteArray.same(ByteArray.from_list(saved), ByteArray.from_list([1u8, 2u8, 3u8, 4u8])),
    ByteArray.same(block, ByteArray.from_list(saved)),
    ByteArray.same(data, ByteArray.from_list([90u8, 1u8, 2u8, 3u8, 4u8, 91u8])) {
        true
    } else { false }
}
