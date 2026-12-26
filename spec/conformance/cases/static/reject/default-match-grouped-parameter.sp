type Box[A: Type] {
    pub field value: A;
    match Box[A] { value: (A).Tag {} };
}
