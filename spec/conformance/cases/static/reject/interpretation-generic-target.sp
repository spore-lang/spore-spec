type Box[A: Type] {
    pub field value: A;
    as A = self.value;
}
