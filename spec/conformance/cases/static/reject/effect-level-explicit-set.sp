effect SendType { fn send(T: Type@<0>) -> Unit; }
fn@<e> relay[E: Effects@<e>](f: () -[E]-> Unit) -[E]-> Unit { f() }
fn send() -[SendType]-> Unit { perform SendType.send(Int) }
fn bad() -[SendType]-> Unit { relay@<0>[SendType](send) }
