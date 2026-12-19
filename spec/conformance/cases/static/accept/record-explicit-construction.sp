type Tagged {
    pub field raw: Int;
    pub erased field tag: Int = 99;
    refines raw;
}
static explicit = Tagged { raw: 47 };
static default_tag: (explicit.tag ~= 99) = refl(99);

type Seconds {
    pub field raw: Int when self >= 0;
    pub fn from(n: Int, erased ok: when (n >= 0)) -> Seconds { Seconds { raw: n } }
}
static delay = Seconds.from(10, ());
