fn@<u> lookup[A: Type@<u>](xs: Array[A], i: Int, d: A) -> A {
    xs.get_or(i, d)
}

static xs = Array.from_list[Int]([4, 8, 4]);
static count: Int = xs.length;
static read: (index: Int, fallback: Int) -> Int = xs.get_or;
static kinds = Array.from_list[Type@<0>]([Int, Bool]);
static ty: Type@<0> = lookup[Type@<0>](kinds, 0, Bool);
