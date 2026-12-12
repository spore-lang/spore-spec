type@<u> Box[A: Type@<u>] {
    pub field value: A;
    as A = self.value;
}

static small = Box@<1>[Type@<0>] { value: Int };
static number = Box[Int] { value: 42 };
static keep = Box[Int -> Int] { value: n => n };
static x: small as _ = number as Int;
static xs: List[small as _] = [(keep as _)(x)];
fn id[A: Type](a: A) -> A { a }
fn flag(box: Box[Bool]) -> Bool { if box as Bool { true } else { false } }
static original = id(number);
static stored: Int = original.value;
static same: Id[Box[Int], original, number] = refl(original);
