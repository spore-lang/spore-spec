effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { perform Ask.get() }
fn bad() -> (() -> Int) {
    handle { read() } with {
        return(let x) => () => x,
        on Ask.get() resume k => () => k(1)()
    }
}
