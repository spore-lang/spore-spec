fn build[A: Type@<0>, B: Type@<0>](x: A, e: Id[A, x, x]) -> List[B] { [] }
fn recall[A: Type@<0>, x: A](e: Id[A, x, x]) -> A { x }
fn forward[A: Type@<0>](x: A, e: Id[A, x, x]) -> Id[A, x, x] { e }
fn pick[A: Type@<0>, x: A]() -> A { x }

fn inferred(x: Int, q: Id[Int, x, x]) { recall(q) }
fn supplied(x: Int, q: Id[Int, x, x]) { recall[_, x](q) }
fn indexed(x: Int, q: Id[Int, x, x]) { forward(x, q) }
fn partial(x: Int, q: Id[Int, x, x]) -> List[List[Bool]] { build[_, List[Bool]](x, q) }

fn line(x: Int, q: Id[Int, x, x], p: Path[Type@<0>, List[Int], List[Bool]]) {
    @i -> p@i @[i = 0 | i = 1 => build(x, q)]
}

fn square(x: Bool, q: Id[Bool, x, x], p: Path[Type@<0>, List[Bool], List[Int]]) {
    @(j, i) -> p@i @[(i = 1 & j = 0) | (j = 0 & i = 0 & j = 0) => build[Bool, _](x, q)]
}

fn from_input(x: Int) { pick[_, x]() }

fn recall_value(x: Int, q: Id[Int, x, x]) -> (recall(q) ~= x) { refl(x) }
fn forward_proof(x: Int, q: Id[Int, x, x]) -> (forward(x, q) ~= q) { refl(q) }

fn other(x: Int, y: Int, v: Id[Int, y, y], w: Id[Int, y, y]) { recall(w) }
fn last_proof(x: Int, y: Int, v: Id[Int, y, y], w: Id[Int, y, y]) -> (forward(y, w) ~= w) {
    refl(w)
}

fn left(
    x: Int, q: Id[Int, x, x], p: Path[Type@<0>, List[Int], List[Bool]],
    f: @i -> p@i @[i = 0 | i = 1 => build(x, q)]
) -> (f@0 ~= build[Int, Int](x, q)) {
    refl([])
}

fn right(
    x: Int, q: Id[Int, x, x], p: Path[Type@<0>, List[Int], List[Bool]],
    f: @i -> p@i @[i = 0 | i = 1 => build(x, q)]
) -> (f@1 ~= build[Int, Bool](x, q)) {
    refl(f@1)
}

fn diagonal(
    x: Bool, q: Id[Bool, x, x], p: Path[Type@<0>, List[Bool], List[Int]],
    f: @(i, j) -> p@i @[(i = 1 & j = 0) | (i = 0 & j = 0) => build[Bool, _](x, q)]
) -> (@i -> p@i @[i = 0 => build(x, q)]) {
    @i => f@(i, i)
}
