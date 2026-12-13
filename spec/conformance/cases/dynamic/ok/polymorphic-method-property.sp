type Box[A: Type] {
    pub field value: A;
    pub method map[B](f: A -> B) -> Box[B] { Box[B] { value: f(self.value) } }
    pub method bind[B](next: A -> Box[B]) -> Box[B] = [B] => f => f(self.value);
}

type View[A: Type] {
    pub field box: Box[A];
    pub property map: [B] -> (A -> B) -> Box[B] = self.box.map;
}

static sample = Box[Int] { value: 41 };
static view = View[Int] { box: sample };
static inc: Int -> Int = x => x + 1;
static apply_to_sample: (Int -> Int) -> Box[Int] = sample.map[Int];
static extracted: Int = apply_to_sample(inc).value;
static inferred: Int = view.map(inc).value;
static explicit: Bool = view.map[Bool](x => x > 0).value;
static chained: Int = sample.bind(x => Box[Int] { value: x * 2 }).value;
