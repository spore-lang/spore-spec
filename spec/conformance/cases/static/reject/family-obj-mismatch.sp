type Option[A: Type] { cases { pub case None; pub case Some { pub field value: A; } } }
Option: Monad { pub static obj: Type -> Type = X => (: Unit, : X); };
