static Endo = Int -> Int;
type Both {
    as fn: Endo = n => n;
    as fn: (Int -> Int) = n => n + 1;
}
