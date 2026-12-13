type Root { cases { case A; case B; } }
type Wrong where Wrong <: Root.A, Wrong <: Root.B;
