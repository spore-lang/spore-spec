@doc.module("""
Pure little-endian and big-endian wire codecs over `ByteArray` using `numeric` fixed-width types.
Write `import bytes;` to read and write unaligned fixed-width integers and IEEE 754 floats in arrays and slices. Offsets are relative to the visible range.
""")

import numeric;

## Reads a little-endian unsigned 16-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn read_u16_le(bytes: ByteArray, offset: Int) -> Option[numeric.U16];

## Writes a little-endian unsigned 16-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn write_u16_le(bytes: ByteArray, offset: Int, value: numeric.U16) -> Option[ByteArray];

## Reads a big-endian unsigned 16-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn read_u16_be(bytes: ByteArray, offset: Int) -> Option[numeric.U16];

## Writes a big-endian unsigned 16-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn write_u16_be(bytes: ByteArray, offset: Int, value: numeric.U16) -> Option[ByteArray];

## Reads a little-endian unsigned 32-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn read_u32_le(bytes: ByteArray, offset: Int) -> Option[numeric.U32];

## Writes a little-endian unsigned 32-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn write_u32_le(bytes: ByteArray, offset: Int, value: numeric.U32) -> Option[ByteArray];

## Reads a big-endian unsigned 32-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn read_u32_be(bytes: ByteArray, offset: Int) -> Option[numeric.U32];

## Writes a big-endian unsigned 32-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn write_u32_be(bytes: ByteArray, offset: Int, value: numeric.U32) -> Option[ByteArray];

## Reads a little-endian unsigned 64-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn read_u64_le(bytes: ByteArray, offset: Int) -> Option[numeric.U64];

## Writes a little-endian unsigned 64-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn write_u64_le(bytes: ByteArray, offset: Int, value: numeric.U64) -> Option[ByteArray];

## Reads a big-endian unsigned 64-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn read_u64_be(bytes: ByteArray, offset: Int) -> Option[numeric.U64];

## Writes a big-endian unsigned 64-bit integer at `offset`. Returns `None` when out of bounds.
pub open fn write_u64_be(bytes: ByteArray, offset: Int, value: numeric.U64) -> Option[ByteArray];

## Reads a little-endian IEEE 754 binary32 at `offset`. Returns `None` when out of bounds.
pub open fn read_f32_le(bytes: ByteArray, offset: Int) -> Option[numeric.F32];

## Writes a little-endian IEEE 754 binary32 at `offset`. Returns `None` when out of bounds.
pub open fn write_f32_le(bytes: ByteArray, offset: Int, value: numeric.F32) -> Option[ByteArray];

## Reads a big-endian IEEE 754 binary32 at `offset`. Returns `None` when out of bounds.
pub open fn read_f32_be(bytes: ByteArray, offset: Int) -> Option[numeric.F32];

## Writes a big-endian IEEE 754 binary32 at `offset`. Returns `None` when out of bounds.
pub open fn write_f32_be(bytes: ByteArray, offset: Int, value: numeric.F32) -> Option[ByteArray];

## Reads a little-endian IEEE 754 binary64 at `offset`. Returns `None` when out of bounds.
pub open fn read_f64_le(bytes: ByteArray, offset: Int) -> Option[numeric.F64];

## Writes a little-endian IEEE 754 binary64 at `offset`. Returns `None` when out of bounds.
pub open fn write_f64_le(bytes: ByteArray, offset: Int, value: numeric.F64) -> Option[ByteArray];

## Reads a big-endian IEEE 754 binary64 at `offset`. Returns `None` when out of bounds.
pub open fn read_f64_be(bytes: ByteArray, offset: Int) -> Option[numeric.F64];

## Writes a big-endian IEEE 754 binary64 at `offset`. Returns `None` when out of bounds.
pub open fn write_f64_be(bytes: ByteArray, offset: Int, value: numeric.F64) -> Option[ByteArray];
