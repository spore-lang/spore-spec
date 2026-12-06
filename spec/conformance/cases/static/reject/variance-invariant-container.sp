type List[A] {
    pub field update: (A) -> List[A];
    cases {
        pub case Empty;
        pub case Item { pub field value: A; pub field rest: List[A]; }
    }
}
type Base { pub field value: Int; }
type Rich <: Base { pub field tag: Bool; }
fn lift(xs: List[Rich]) -> List[Base] { xs }
