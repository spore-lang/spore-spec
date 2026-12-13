type Reading { pub field raw: Int; as super = raw; }
type Forged <: Reading { pub property raw: Int = 42; }
