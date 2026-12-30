static hex_int: Int = 0xFF_00;
static oct_int: Int = 0o77;
static bin_int: Int = 0b1010_0101;
static dec_rat: Rat = 0.1;
static whole_rat: Rat = 1.0;
static sci_rat: Rat = 1e-3;

static u8_max = 255u8;
static u16_hex = 0xFFFFu16;
static u32_bin = 0b1010u32;
static u64_oct = 0o77u64;

static i8_min = -128i8;
static i8_max = 127i8;
static i16_min = -32768i16;
static i32_min = -2147483648i32;
static i64_min = -9223372036854775808i64;

static f32_int = 1f32;
static f32_neg_zero = -0.0f32;
static f64_sci = 1.5e-2f64;

fn local_shadow_ignored() -> Bool {
    let F32 = 1;
    let x = 0.5f32;
    true
}
