static Lazy = Refined[Int, x => (() -> Int)];
static sample: Lazy = Lazy { value: 47, valid: () => 99 };
static delayed_type: Type@<0> = (sample.valid() ~= 99);
