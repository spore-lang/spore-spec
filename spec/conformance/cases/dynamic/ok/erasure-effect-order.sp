effect Ask { fn first() -> Int; fn second() -> Int; }

fn ignore(x: Int, y: Int) -> Int { 0 }
fn ask() -[Ask]-> Int { ignore(perform Ask.first(), perform Ask.second()) }

static aborted: Int = handle { ask() } with {
    on Ask.first() resume _ => 7,
    on Ask.second() resume _ => 8
};
static order: Int = handle { ask() } with {
    on Ask.first() resume k => 10 * k(1) + 1,
    on Ask.second() resume k => 10 * k(2) + 2
};
