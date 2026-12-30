# Declaring a numeric primitive in standard builtin instead of standard numeric is rejected.
pub primitive type F32 {
    pub primitive fn from_int(x: Int) -> F32;
}
