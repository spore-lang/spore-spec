type Consumer { pub field read: (erased h: Int) -> Int; }
type Reader where Reader <: Consumer { pub method read(h: Int) -> Int { h } }
