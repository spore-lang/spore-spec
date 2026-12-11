import cubical;

static witness = cubical.Path.refl(1);
static constant: cubical.Path[Int, 1, 1] = witness;

fn@<k> path_type[T: Type@<k>](x: T, y: T) -> Type@<k> { cubical.Path[T, x, y] }

fn@<u> expand[A: Type@<u>, a: A, b: A](p: cubical.Path[A, a, b])
    -> (@i -> A@[i = 0 => a, i = 1 => b]) { p }

fn@<u> fold[A: Type@<u>, a: A, b: A](p: @i -> A@[i = 0 => a, i = 1 => b])
    -> cubical.Path[A, a, b] { p }

fn@<u> start[A: Type@<u>](a: A) -> (cubical.Path.refl(a)@0 ~= a) { Id.refl(a) }
fn@<u> end[A: Type@<u>](a: A) -> (cubical.Path.refl(a)@1 ~= a) { Id.refl(a) }
