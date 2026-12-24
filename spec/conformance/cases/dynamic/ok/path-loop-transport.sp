fn carry(p: Bool ~~ Bool, b: Bool) -> Bool {
    Id.transport[Type@<0>, Bool, Bool](X => X, Path.to_id(p), b)
}

static via_id: Bool = carry(Path.refl(Bool), false);
static constant_family: Bool = Path.transport[Type@<0>, Bool, Bool](
    _ => Bool, Path.refl(Bool), false
);
