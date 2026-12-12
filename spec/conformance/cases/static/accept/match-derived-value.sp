type HasSum { pub field sum: Int; }
type Point <: HasSum {
    pub field x: Int;
    pub field y: Int;
    pub property sum: Int = self.x + self.y;
}

fn is_answer(p: Point) -> Bool {
    match p.sum { 42 => true, _ => false }
}
fn project(view: HasSum) -> Int {
    match view { HasSum { sum: let n } => n }
}
fn agree(p: Point) -> (project(p) ~= p.sum) { refl(p.sum) }
