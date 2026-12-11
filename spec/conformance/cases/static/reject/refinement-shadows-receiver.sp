type Switch {
    pub field enabled: Bool;
    method bad() -> Type@<0> { Unit when self.enabled }
}
