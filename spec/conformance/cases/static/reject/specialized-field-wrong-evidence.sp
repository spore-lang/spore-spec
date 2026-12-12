type Zero {
    pub field n: Int = 0;
    pub field proof: (n ~= 0);
}
type One <: Zero { pub property n: Int = 1; }
static invalid = One { proof: refl(1) };
