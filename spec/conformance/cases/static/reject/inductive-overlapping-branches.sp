type Root { cases { A; B; } }
type Wrong where Wrong <: Root.A, Wrong <: Root.B;
