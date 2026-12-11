type Two {
    as Type@<0> = Int;
    as Type@<1> = Type@<0>;
}
fn ambiguous(t: Two, x: t as _) -> Unit { () }
