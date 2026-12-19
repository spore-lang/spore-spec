static Octet = Int when (self >= 0, self < 256);
type NonEmpty[A: Type] {
    pub field raw: List[A];
    pub erased field ok: when (List[A].Item { ... } = raw);
    refines raw;
}
static bytes: NonEmpty[Octet] = [0, 255];
type Transform { pub field run: Int -> Int; refines run; }
static increment: Transform = x => x + 1;
