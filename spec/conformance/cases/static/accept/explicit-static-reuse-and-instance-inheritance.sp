type Parent {
    pub field value: Int;
    pub static step: Int = 1;
    pub fn read(item: Parent) -> Int { item.value }
    pub method next() -> Int { self.value + Parent.step }
    pub method unchanged() -> Self { self }
}
type Child {
    pub field tag: Str;
    pub static step: Int = 10;
    pub static read: Parent -> Int = Parent.read;
    pub fn copied(item: Child) -> Int { Parent.read(item) }
}
impl Child <: Parent;
static original: Child = Child { value: 1, tag: "child" };
static retained: Child = original.unchanged();
static read: Int = Child.read(original);
static copied: Int = Child.copied(original);
fn inherited_method_keeps_owner() -> (original.next() ~= 2) { builtin.path.refl }
