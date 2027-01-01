type Base {
    pub field value: Int;
}

cyclic type Sub <: Base {
    pub field value: Int;
    pub field next: Sub;
}
