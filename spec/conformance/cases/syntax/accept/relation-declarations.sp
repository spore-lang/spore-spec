impl A <: B; impl B :> A; impl A <: B { method value() -> Int = 1; field ok: (1 ~= 1) = builtin.path.refl; }; impl@<u>[T <: A] F@<u>[T] <: G[T] {}; type Many {}
impl Many <: A;
impl Many <: B; type Abstraction {}
impl Abstraction :> C;
impl Abstraction :> D;
