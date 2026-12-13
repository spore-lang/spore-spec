type Consumer { pub field read: (erased h: Int) -> Int; }
type Fixed where Fixed <: Consumer { pub method read(erased h: Int) -> Int { 42 } }
