cyclic type Node { value: Int; }
fn f() -> Int { (rec { let x = Node { value: 1 }; x }).value }
