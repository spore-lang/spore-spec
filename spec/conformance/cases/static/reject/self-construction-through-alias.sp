type Empty {
    method wrong() -> Self {
        let Target = Self;
        Target {}
    }
}
