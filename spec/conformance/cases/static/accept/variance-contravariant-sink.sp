type Sink[-A] {
    pub field accept: (A) -> (:);
}
type Base { pub field value: Int; }
type Rich <: Base { pub field tag: Bool; }
fn use_sink(s: Sink[Base]) -> Sink[Rich] { s }
