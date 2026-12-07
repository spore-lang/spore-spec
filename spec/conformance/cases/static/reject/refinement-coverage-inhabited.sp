type State { cases { pub case On; pub case Off; } }
static Enabled = State when (State.On {} = self);
fn missing(x: Enabled) -> Int { match x { State.Off {} => 0 } }
