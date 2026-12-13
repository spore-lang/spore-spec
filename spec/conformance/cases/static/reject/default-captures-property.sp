type Bad {
    pub field x: Int;
    pub property doubled: Int = x * 2;
    pub field copy: Int = self.doubled;
}
