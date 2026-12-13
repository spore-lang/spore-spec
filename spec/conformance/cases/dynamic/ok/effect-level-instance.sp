effect@<u> Ask[A: Type@<u>] { fn get() -> A; }
fn read() -[Ask@<0>[Int]]-> Int { Ask@<0>[Int].get() }
static answer = handle read() { Ask@<0>[Int].get() => k => k(42) };
