static rec = Nat.induct;
fn count(n: Nat) -> Int { rec(_ => (Int -> Int), x => x, (_, ih) => x => ih(x + 1), n)(0) }
fn length(xs: List[Int]) -> Int {
    let fold = List.inductor[Int];
    fold(_ => (Int -> Int), x => x, (_, _, ih) => x => ih(x + 1), xs)(0)
}
