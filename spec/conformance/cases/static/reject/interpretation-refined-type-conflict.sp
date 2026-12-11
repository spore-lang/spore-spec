type Box <: Refined[Type@<0>, t => Unit] {
    as Type@<0> = Int;
}
fn ambiguous(box: Box, value: box as _) -> Int { 0 }
