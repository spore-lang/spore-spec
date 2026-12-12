type@<u> Box[T]: Type@<u>
where
    T: Type@<u>,
    T <: Comparable,
    Box[T] <: Container[T],
    Box[T] <: Display,
{
    pub static label: Named = Named { name: "Box" };
    pub field value: T;
    pub method render() -> Str { "Box" }
}
type Parent where Parent :> Child, Parent :> Other;
type Vec[A, n: Nat] { cases { case Nil where Nil <: Vec[A, zero], Nil :> Empty; } }
