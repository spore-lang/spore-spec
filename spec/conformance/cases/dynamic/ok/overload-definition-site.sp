fn ordinary(x: Int) -> Int { 0 }
fn nonzero(x: Int.NonZero) -> Int { 1 }
overload classify { ordinary; nonzero; }

fn generic[T <: Int](x: T) -> Int { classify(x) }
static two: Int.NonZero = 2;
static plain = classify(2);
static refined = classify(two);
static fixed = generic[Int.NonZero](two);
