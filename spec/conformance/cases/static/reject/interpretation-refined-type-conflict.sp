type Box <: Refined[Type@<0>, t => Unit] {
    as type: Type@<0> = Int;
}
fn ambiguous(box: Box, value: box) -> Int { 0 }
