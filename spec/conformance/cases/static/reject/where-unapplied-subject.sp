type Named { pub field name: Str; }
type Entry[T: Type] where Entry: Named {
    pub static name: Str = "entry";
}
