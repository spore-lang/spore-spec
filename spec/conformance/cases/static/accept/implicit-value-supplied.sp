fn select[A, chosen: A](fallback: A) -> A { chosen }
fn first[A](x: A, y: A) -> A { select[_, x](y) }
