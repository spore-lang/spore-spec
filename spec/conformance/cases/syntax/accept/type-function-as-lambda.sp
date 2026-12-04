type Box[A] { field value: A; pub static make: A -> Box[A] = value => Box[A] { value: value }; }
