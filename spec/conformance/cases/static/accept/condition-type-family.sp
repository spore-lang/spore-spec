type Switch {
    pub field enabled: Bool;
    pub field payload: Type@<0>;
    match = self.enabled;
    as Type@<0> = self.payload;
    pub method evidence_type() -> Type@<0> { when (self.enabled) }
}

fn witness(s: Switch, h: s.evidence_type()) -> IsTrue(s.enabled) { h }
fn choose(s: Switch, x: s, use: when (s) -> s) -> s {
    if h: s { use(h) } else { x }
}
static off = Switch { enabled: false, payload: Int };
static fallback: Int = choose(off, 42, p => match p {});

fn as_evidence(b: Bool, h: b) -> when (b) { h }
fn empty_elements(xs: List[false]) -> List[Empty] { xs }
fn id[A: Type](x: A) -> A { x }
static inferred = id(false);
static flag: Bool = inferred;

static TrueBool = Refined[Bool, IsTrue];
static yes: TrueBool = TrueBool { value: true, valid: () };
