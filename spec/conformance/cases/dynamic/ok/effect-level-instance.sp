effect@<u> Ask[A: Type@<u>] { fn get() -> A; }
fn read() -[Ask@<0>[Int]]-> Int { perform Ask@<0>[Int].get() }
static answer = handle { read() } with { on Ask@<0>[Int].get() => 42 };
