type@<u> Box[A: Type@<u>] {
    pub field value: A;
    as type: Type@<u> = A;
    as fn: (A -> A) = x => x;
}

static number = Box[Int] { value: 42 };
static x: number = number.value;
static xs: List[number] = [number(x)];
fn id[A: Type](a: A) -> A { a }
static original = id(number);
static stored: Int = original.value;
static same: Id[Box[Int], original, number] = refl(original);
