fn use[B <: A, C :> B](D <: A, E :> B, _: (B <: A), value: B) -> B { value } static f = (T <: A, x: T) => x; static F = (T :> A, x: T) -> T;
