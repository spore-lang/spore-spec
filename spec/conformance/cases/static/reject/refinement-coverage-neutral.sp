type State { cases { pub case On; pub case Off; } }
fn missing(flag: Bool, x: State when flag) -> Int {
    match x { State.On {} => 0 }
}
