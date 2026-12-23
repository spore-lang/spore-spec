static xs = Array.from_list[Int]([4, 8, 4]);
static count: xs.length ~= 3 = refl(3);
static hit: xs.get_or(1, 0) ~= 8 = refl(8);
static before: xs.get_or(-1, 7) ~= 7 = refl(7);
static past: xs.get_or(3, 5) ~= 5 = refl(5);
static empty: Array.from_list[Int]([]).get_or(0, 9) ~= 9 = refl(9);
static kinds = Array.from_list[Type@<0>]([Int, Bool]);
static ty: kinds.get_or(0, Bool) ~= Int = refl(Int);
