type Sequence[+A] {
    cases {
        pub case Empty;
        pub case Item { pub field value: A; pub field rest: Sequence[A]; }
    }
}
type Base { pub field value: Int; }
type Rich <: Base { pub field tag: Bool; }
fn lift(xs: Sequence[Rich]) -> Sequence[Base] { xs }
