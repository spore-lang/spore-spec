type Child <: Refined[Int -> Int, f => Unit] {
    as (Int -> Int) = n => n + 1;
}
fn ambiguous(child: Child) -> Int { child(42) }
