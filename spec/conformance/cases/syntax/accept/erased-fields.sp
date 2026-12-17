type Checked[A: Type, P: A -> Type] {
    pub field value: A;
    pub erased field valid: P(value);
    erased field hint: Int = 0;
    field erased: Int;
}
