type Switch {
    pub field enabled: Bool;
    pub field payload: Type@<0>;
    match = self.enabled;
    as Type@<0> = self.payload;
    pub method evidence_type() -> Type@<0> { when (self.enabled) }
}

fn witness(s: Switch, h: s.evidence_type()) -> when (s.enabled) { h }
fn choose(s: Switch, x: s as Type, use: when (s) -> s as _) -> s as _ {
    if h: s { use(h) } else { x }
}
static off = Switch { enabled: false, payload: Int };
static fallback: Int = choose(off, 42, p => match p {});

fn empty_elements(xs: List[when (false)]) -> List[Empty] { xs }

static TrueBool = Refined[Bool, b => when (b)];
static yes: Bool when (self) = TrueBool { value: true, valid: () };
fn proof(x: TrueBool) -> when (x.value) { x.valid }
