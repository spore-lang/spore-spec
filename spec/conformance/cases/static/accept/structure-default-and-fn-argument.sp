type Operations {
    pub field name: Str = "default";
    pub field keep: Int -> Int;
}
type Item {
    pub fn keep(x: Int) -> Int { x }
    pub static operations: Operations = Operations { keep: Item.keep };
}
static operations: Operations = Item.operations;
