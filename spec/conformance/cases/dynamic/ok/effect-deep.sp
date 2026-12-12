effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { perform Ask.get() }
fn sum() -[Ask]-> Int { read() + read() }
static answer: Int = handle { sum() } with {
    return(let x) => x + 1,
    on Ask.get() resume k => k(20) + 1
};
