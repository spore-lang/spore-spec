type Box[A: Type] {
    pub field value: A;
    pub fn make(value: A) -> Box[A] { Box[A] { value: value } }
    pub fn keep[T: Type](value: T) -> T { value }
}
static boxed: Box[Int] = Box[Int].make(1);
static kept: Str = Box.keep[Str]("one");
