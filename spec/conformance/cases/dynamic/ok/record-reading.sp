type Reading[A: Type] {
    pub field value: A;
    pub field timestamp: Int;
    as super = value;
}
fn larger[T <: Int](a: T, b: T) -> T { if a >= b { a } else { b } }
static a = Reading[Int] { value: 9, timestamp: 10 };
static b = Reading[Int] { value: 15, timestamp: 20 };
static winner = larger(a, b);
static value: Int = winner;
static timestamp = winner.timestamp;
