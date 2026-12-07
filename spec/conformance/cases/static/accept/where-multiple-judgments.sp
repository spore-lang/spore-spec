type Named { pub field name: Str; }
type Described { pub field name: Str; pub field count: Int = 0; }
type Existing { pub field id: Int; }
type Record where Record: Named, Record: Described, Record :> Existing {
    pub field id: Int;
    pub static name: Str = "record";
}
type View[T] where T :> Existing, T: Named;
static view: View[Record] = View[Record] {};
