type Flag { cases { case On; case Off; } }
fn pick() -> Type@<0> { Flag.On }
type Gate {
    pub field flag: Flag;
    match Gate { flag: pick() {} };
}
