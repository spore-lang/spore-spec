type Proven { pub field value: Int; pub field zero: (value ~= 0); }
type Item { pub static proof: Proven = Proven { value: 1 }; }
