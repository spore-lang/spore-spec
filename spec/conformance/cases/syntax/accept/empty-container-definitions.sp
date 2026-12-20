pub module Empty;
module Outer { pub type Unit; pub type Flag { cases { case On; case Off; } } }
type Derived[A] <: Base[A];

type Indexed[A] { cases { case Empty <: Indexed[A]; } }
module Local;
type Marker;
static result = { Marker {} };
