effect SendType { fn send(T: Type@<0>) -> Unit; }
fn apply[E: Effects](f: () -[E]-> Unit) -[E]-> Unit { f() }
fn@<e> relay[E: Effects@<e>](f: () -[E]-> Unit) -[E]-> Unit { apply(f) }
fn send() -[SendType]-> Unit { perform SendType.send(Int) }
fn pure() -> Unit { () }
fn high() -[SendType]-> Unit { relay@<1>[SendType](send) }
fn low() -> Unit { relay(pure) }
