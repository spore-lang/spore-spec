type Box {
    pub field property: Int;
    pub property doubled: Int = self.property * 2;
    pub property apply: [B] -> (Int -> B) -> B = f => f(self.property);
}
