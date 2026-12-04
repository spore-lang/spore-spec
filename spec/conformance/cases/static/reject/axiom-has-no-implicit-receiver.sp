type Counter {
    pub field value: Int;
    axiom static wrong: (self.value ~= self.value);
}
