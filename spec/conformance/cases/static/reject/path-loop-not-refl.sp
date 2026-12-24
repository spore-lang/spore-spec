fn bad(p: Bool ~~ Bool, b: Bool) -> (
    Id.transport[Type@<0>, Bool, Bool](X => X, Path.to_id(p), b) ~= b
) {
    Id.refl(b)
}
