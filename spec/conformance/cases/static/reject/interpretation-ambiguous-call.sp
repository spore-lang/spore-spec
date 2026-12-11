type Both {
    as (Int -> Int) = n => n;
    as (Str -> Str) = s => s;
}
fn ambiguous(f: Both) -> Int { (f as _)(42) }
