type Status {
    pub field code: Int;
    match 0 = self.code;
    match = self.code > 0;
}
