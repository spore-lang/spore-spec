type Box[A] { field value: A; pub fn get(value: Box[A]) -> A { value.value } method get() -> A { let value: Box[A] = self; Box[A].get(value) } }
