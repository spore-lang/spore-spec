type Packed { pub field carrier: Type@<0>; pub field value: carrier; from value; }
static packed: Packed = 47;
type Enabled { pub field flag: Bool; pub field proof: when (flag); }
fn enabled(x: Enabled) -> Int {
    match x { Enabled { flag: Bool.True {}, ... } => 1 }
}
