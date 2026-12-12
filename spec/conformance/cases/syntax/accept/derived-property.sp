type Box {
    pub field value: Int;
    pub property doubled: Int = self.value * 2;
    pub property apply: [B] -> (Int -> B) -> B = f => f(self.value);
}
