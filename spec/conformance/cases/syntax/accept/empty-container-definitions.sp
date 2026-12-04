pub module Empty;
module Outer { pub type Unit; pub type Flag { cases { pub case On; pub case Off; } } }
type Derived[A] ;
impl[A] Derived[A] <: Base[A];
type Indexed[A] { cases { case Empty <: Indexed[A]; } }
static result = { module Local; type Marker; Marker {} };
