type Box[A] {
    field value: A;
    pub fn get(value: Box[A]) -> A { value.value }
    method get() -> A { Box[A].get(self) }
}
