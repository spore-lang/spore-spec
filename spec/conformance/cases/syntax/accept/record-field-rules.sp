type Count {
    pub field n: Int;
    refines n;
}
type Reading { pub field raw: Int; as super: Int = raw; }
static refines = 1;
static from = refines;
static super = from;
