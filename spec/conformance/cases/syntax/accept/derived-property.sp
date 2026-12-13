type Box {
    pub field value: Int;
    pub property doubled: Int = value * 2;
    pub property apply: [B] -> (Int -> B) -> B = f => f(value);
}
