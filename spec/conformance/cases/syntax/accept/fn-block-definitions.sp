pub fn@<u> keep[A: Type@<u>](value: A) -> A { value }
fn nested() -> Int { fn local(value: Int) { value } local(1) }
fn proof(x: Int) -> (x ~= x) { builtin.path.refl }
fn record() -> R { R { value: 1 } }
fn computed_type() -> (Wrapper { element: Int }.element) { 1 }
fn add(x: Int) -> (Int -> Int) { y => x + y }
static after = nested();
