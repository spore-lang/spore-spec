pub module Empty;
module Outer { pub type Unit; pub type Flag { cases { On; Off; } } }
type Derived[A] <: Base[A];

type Indexed[A] { cases { Empty <: Indexed[A]; } }
module Local;
type Marker;
static result = { Marker {} };
