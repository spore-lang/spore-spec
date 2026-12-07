type State {
    cases { pub case Ready; pub case Waiting; }
    match State.Ready {};
}
static Ready = State when self;
fn choose(x: State) -> Ready {
    if x { let original = x; original } else { State.Ready {} }
}
fn explicit(x: State) -> Ready {
    match x { State.Ready {} => x, _ => State.Ready {} }
}
