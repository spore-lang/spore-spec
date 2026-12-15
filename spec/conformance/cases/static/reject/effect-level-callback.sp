fn relay[E: EffectSet](f: () -[E]-> Unit) -[E]-> Unit { f() }
fn pure() -> Unit { () }
fn bad() -> Unit { relay@<0>(pure) }
