type Decision[P: Type] {
    cases {
        Yes { pub field proof: P; }
        No;
    }
    match Decision[P].Yes { ... };
}
fn hit[P: Type](d: Decision[P].Yes) -> when (d) { () }
fn miss[P: Type](d: Decision[P].No, h: when (d)) -> Empty { h }
fn prove(d: Decision[Int].Yes) -> when (d) {
    if h: d { h } else { match h(()) {} }
}
