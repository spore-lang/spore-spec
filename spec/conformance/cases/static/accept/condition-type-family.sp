type Switch {
    pub field enabled: Bool;
    pub field payload: Type@<0>;
    match = self.enabled;
    as Type@<0> = self.payload;
    pub method evidence_type() -> Type@<0> { when (self.enabled) }
}

fn witness(s: Switch, h: s.evidence_type()) -> s.enabled as Type { h }
fn choose(s: Switch, x: s as Type, use: when (s) -> s as _) -> s as _ {
    if h: s { use(h) } else { x }
}
static off = Switch { enabled: false, payload: Int };
static fallback: Int = choose(off, 42, p => match p {});

fn as_evidence(b: Bool, h: b as Type) -> when (b) { h }
fn empty_elements(xs: List[false as _]) -> List[Empty] { xs }
fn id[A: Type](x: A) -> A { x }
static inferred = id(false);
static flag: Bool = inferred;

static TrueBool = Refined[Bool, b => b as _];
static yes: TrueBool = TrueBool { value: true, valid: () };
