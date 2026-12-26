type Label[A: Type];
type Family[A: Type] { pub static label: Label[A] = Label[A] {}; }
type Wanted[l: Label[Int]];
static wrong = Wanted[Family[Str].label];
