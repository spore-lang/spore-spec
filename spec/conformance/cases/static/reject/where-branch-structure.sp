type Kind { cases { case Left; } }
type Item { cases { case A where A: Kind.Left; } }
