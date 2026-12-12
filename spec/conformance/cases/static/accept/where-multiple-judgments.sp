type Named { pub field name: Str; }
type Described <: Named { pub field count: Int = 0; }
type Existing { pub field id: Int; }
type Record where Record: Type@<0>, Record :> Existing {
    pub field id: Int;
    pub static description: Described = Described { name: "record" };
}
type View[T] where T :> Existing, T: Type;
type Entry[d] where d: Named { pub field name: Str = d.name; }
Record.description: Named;
static view: View[Record] = View[Record] {};
