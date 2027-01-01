type Plain {
    pub field value: Int;
    pub field next: Plain;
}

fn bad() -> Plain {
    rec {
        let a = Plain { value: 1, next: b };
        let b = Plain { value: 2, next: a };
        a
    }
}
