type Parent { cases { A; B; } }
type Child <: Parent { cases { A <: Parent.A; Extra; } }
