effect@<u> Tag[A: Type@<u>] { fn get() -> Int; }
fn read() -[Tag@<1>[Type@<0>]]-> Int { Tag@<1>[Type@<0>].get() }
static answer = handle read() { Tag@<1>[Type@<0>].get() => k => k(42) };
