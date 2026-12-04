type Counter {
    pub static step: Int = 1;
    method wrong() -> Int {
        let Target = Self;
        Target.step
    }
}
