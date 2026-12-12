static@<u> Path = [A: Type@<u>, a: A, b: A] => @i -> A @[i = 0 => a, i = 1 => b];
static@<u> Square = [
    A: Type@<u>, a00: A, a01: A, a10: A, a11: A,
    left: Path[A, a00, a01], right: Path[A, a10, a11],
    bottom: Path[A, a00, a10], top: Path[A, a01, a11]
] => @(i, j) -> A @[
    i = 0 => left@j, i = 1 => right@j,
    j = 0 => bottom@i, j = 1 => top@i
];

fn@<u, v> map_dependent_path[A: Type@<u>, B: A -> Type@<v>, a: A, b: A](
    f: (x: A) -> B(x), p: Path[A, a, b]
) -> (@i -> B(p@i) @[i = 0 => f(a), i = 1 => f(b)]) {
    @i => f(p@i)
}
type@<u> Edge[A: Type@<u>, a: A, b: A] {
    field witness: Path[A, a, b];
}
fn@<u> constant_square[A: Type@<u>](a: A) -> (
    @(i, j) -> A @[i = 0 => a, i = 1 => a, j = 0 => a, j = 1 => a]
) {
    @(i, j) => a
}
fn@<u> swap_constant[A: Type@<u>](a: A) -> (
    @(i, j) -> A @[i = 0 => a, i = 1 => a, j = 0 => a, j = 1 => a]
) {
    let sq = constant_square(a);
    @(i, j) => sq@(j, i)
}
fn@<u> store_line[A: Type@<u>](a: A) -> Edge[A, a, a] {
    let sq = constant_square(a);
    let line: Path[A, a, a] = sq@0;
    Edge[A, a, a] { witness: line }
}
fn@<u> return_line[A: Type@<u>](a: A) -> Path[A, a, a] {
    let sq = constant_square(a);
    sq@1
}
static@<u> nested = [A: Type@<u>, a: A] => @i -> (
    @j -> A @[j = 0 => a, j = 1 => a]
) @[i = 0 => (@_ => a), i = 1 => (@_ => a)];
# A dimension cannot be bound by let, returned as an ordinary result or stored in a field.
# The operations above are valid because sq@0 is a path.
