type Probe {
    pub field cell: Ref[Int];
    pub property current: Int = Ref.get(cell);
}
