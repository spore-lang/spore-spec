static Endo = Int -> Int;
type Both {
    as Endo = n => n;
    as (Int -> Int) = n => n + 1;
}
