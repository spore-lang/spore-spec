effect Ask { fn first() -> Int; fn second() -> Int; }

fn ignore(x: Int, y: Int) -> Int { 0 }
fn ask() -[Ask]-> Int { ignore(Ask.first(), Ask.second()) }

static aborted: Int = handle ask() {
    Ask.first() => _ => 7,
    Ask.second() => _ => 8
};
static order: Int = handle ask() {
    Ask.first() => k => 10 * k(1) + 1,
    Ask.second() => k => 10 * k(2) + 2
};
