type Packed { pub field carrier: Type@<0>; pub field value: carrier; }
fn pack[A: Type@<0>](x: A) -> Packed { Packed { carrier: A, value: x } }
static packed = pack(47);
static unpacked: Int = packed.value;
type Enabled { pub field flag: Bool; pub field proof: when (flag); }
fn enabled(x: Enabled) -> Int {
    match x { Enabled { flag: Bool.True {}, ... } => 1 }
}
