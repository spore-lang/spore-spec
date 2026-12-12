type State { cases { case On; case Off; } }
fn missing(flag: Bool, x: State when flag) -> Int {
    match x { State.On {} => 0 }
}
