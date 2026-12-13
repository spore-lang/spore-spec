type@<u> Operations[A: Type@<u>] {
    pub field data: A;
    pub field Element: Type@<u> = A;
    pub field transform: A -> A = x => x;
    pub field identity: (transform(data) ~= data);
    pub field@<v> choose: [B: Type@<v>] -> (B, B) -> B = [B] => (a, b) => a;
    method apply(value: A) -> A { self.transform(value) }
}
static operations: Operations[Int] = Operations[Int] { data: 1, identity: builtin.refl(1) };
