type Switch {
    cases { pub case Off; pub case On; }
    match Switch.On {};
}
fn choose(x: Int, state: Switch) -> Int {
    if let x = 42, state { x } else { x }
}
static inner: Int = choose(7, Switch.On {});
static outer: Int = choose(7, Switch.Off {});
