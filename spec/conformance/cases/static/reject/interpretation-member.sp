type Inner { pub field value: Int; }
type Outer { pub field inner: Inner; as Inner = self.inner; }
fn wrong(x: Outer) -> Int { x.value }
