static Lazy = Refined[Int, x => (() -> Int)];
static sample: Lazy = Lazy { value: 47, valid: () => 99 };
static payload: Int = sample.valid();
