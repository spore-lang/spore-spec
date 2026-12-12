type Box[A] {
    pub field value: A;
    pub property map[B]: (A -> B) -> Box[B] = f => Box[B] { value: f(self.value) };
}
