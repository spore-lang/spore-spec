type F[A: Type];
F: C { pub static obj: Type -> Type = A => F[A]; pub fn id[A](value: A) -> A { value } };
[A: Type] F[A]: Named[A];
module nested { type T; T: Tag; }
