static Witness = Refined[Int, x => Int];
static pair: Witness = Witness { value: 47, valid: 99 };
static proof_type: Type@<0> = (pair.valid ~= 99);
