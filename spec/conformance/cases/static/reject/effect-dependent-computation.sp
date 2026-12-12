effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { perform Ask.get() }
type Index[n: Int];
fn bad(x: Index[read()]) -> Unit { () }
