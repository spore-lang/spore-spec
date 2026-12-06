type Open { pub field value: Int; }
type Rich <: Open { pub field hidden: Int; }

fn read(value: Open) -> Int { match value { Open { value: let item } => item } }
static observed: Int = read(Rich { value: 1, hidden: 2 });
