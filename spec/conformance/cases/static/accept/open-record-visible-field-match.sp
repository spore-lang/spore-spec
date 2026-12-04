type Open { pub field value: Int; }
type Rich { pub field hidden: Int; }
impl Rich <: Open;
fn read(value: Open) -> Int { match value { Open { value: let item } => item } }
static observed: Int = read(Rich { value: 1, hidden: 2 });
