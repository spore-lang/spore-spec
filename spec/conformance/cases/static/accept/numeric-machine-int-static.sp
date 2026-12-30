import numeric;

fn id_u32(x: numeric.U32) -> (x ~= x) { refl(x) }
fn path_i64(x: numeric.I64) -> (x ~~ x) { Path.refl(x) }

static byte_alias: (Byte ~= numeric.U8) = refl(numeric.U8);
static sat_u8: (numeric.U8.add_sat(250u8, 10u8) ~= 255u8) = refl(255u8);
static wrap_u8: (numeric.U8.add_wrap(250u8, 10u8) ~= 4u8) = refl(4u8);
static neg_i8: (numeric.I8.negate_sat(-128i8) ~= 127i8) = refl(127i8);
static band_u32: (numeric.U32.bit_and(0xF0F0u32, 0x0FF0u32) ~= 0x00F0u32) = refl(0x00F0u32);
static shr_i32: (numeric.I32.shr(-8i32, 1u8) ~= -4i32) = refl(-4i32);

fn div_u16(x: numeric.U16, y: numeric.U16.NonZero) -> numeric.U16 { numeric.U16.divide(x, y) }
static q_u16: numeric.U16 = div_u16(20u16, 3u16);

fn not_slash(b: Byte, erased h: when (47u8 = b) -> Empty) -> Byte { b }
fn match_byte(b: Byte) -> Byte {
    match b {
        47u8 => 47u8,
        _ => not_slash(b, _),
    }
}
