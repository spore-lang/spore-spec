type Decision[P: Type] {
    cases {
        case Yes { pub field proof: P; }
        case No;
    }
    match Decision[P].Yes { ... };
}

static Alias = Decision[Int];
fn choose(d: Alias) -> Int { if d { 1 } else { 0 } }
fn extract(d: Alias) -> Int {
    if Decision[Int].Yes { proof: let h } = d { h } else { 0 }
}
