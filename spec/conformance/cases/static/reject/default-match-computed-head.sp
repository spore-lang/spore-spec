type Flag { cases { On; Off; } }
fn pick() -> Type@<0> { Flag.On }
type Gate {
    pub field flag: Flag;
    match Gate { flag: pick() {} };
}
