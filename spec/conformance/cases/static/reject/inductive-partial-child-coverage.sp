type Parent { cases { case A; case B; } }
type Child <: Parent { cases { case A <: Parent.A; case Extra; } }
