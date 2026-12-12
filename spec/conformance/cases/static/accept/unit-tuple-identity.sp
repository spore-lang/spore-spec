import builtin;

static from_tuple: builtin.Unit = ();
static from_record: (:) = builtin.Unit {};
fn unique(x: (:)) -> (x ~= ()) { refl(x) }
fn@<v> compute[C: (:) -> Type@<v>](base: C(()), x: (:)) -> C(x) {
    builtin.Unit.inductor(C, base, x)
}
module local {
    type Unit { pub field value: Int; }
    static standard: (:) = ();
    static own: Unit = Unit { value: 1 };
}
