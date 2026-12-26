type F[T: Type] { pub field value: T; }
static low = F@<0>[Int] { value: 0 };
static high = F@<1>[Type@<0>] { value: Int };
