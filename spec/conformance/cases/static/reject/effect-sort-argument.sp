fn relay[E: EffectSet](cb: () -[E]-> Unit) -[E]-> Unit { cb() }
fn pure() -> Unit { () }
fn bad() -> Unit { relay[Int](pure) }
