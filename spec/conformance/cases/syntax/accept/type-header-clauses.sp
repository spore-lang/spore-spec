type@<u> Box[T: Type@<u>]
    : Type@<u>
    : Named, Versioned
    <: Container[T], Display
{
    pub static name: Str = "Box";
    pub field value: T;
    pub method render() -> Str { self.name }
}
type Parent :> Child, Other;
type Vec[A, n: Nat] { cases { case Nil <: Vec[A, zero] :> Empty; } }
