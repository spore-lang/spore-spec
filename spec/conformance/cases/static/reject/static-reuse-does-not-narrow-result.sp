type Parent {
    pub field value: Int;
    pub fn keep(value: Parent) -> Parent { value }
}
type Child <: Parent {
    pub field tag: Str;
    pub static wrong: Child -> Child = Parent.keep;
}
