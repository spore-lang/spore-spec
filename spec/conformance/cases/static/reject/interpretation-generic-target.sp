type Box[A: Type] {
    pub field value: A;
    as type: A = self.value;
}
