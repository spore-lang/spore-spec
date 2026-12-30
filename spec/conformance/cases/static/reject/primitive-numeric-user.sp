# Declaring a primitive type in a user package's numeric.sp grants no primitive status.
pub primitive type U8 {
    pub primitive static min: U8;
    pub primitive fn to_int(x: U8) -> Int;
}
