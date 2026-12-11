type Bad {
    pub field x: Int;
    pub property doubled: Int = self.x * 2;
    pub field copy: Int = self.doubled;
}
