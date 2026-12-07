static Witness = Refined[Int, x => Int];
static pair: Witness = Witness { value: 47, valid: () => 99 };
static proof_data: Int = pair.valid();
