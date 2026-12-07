type@<u> Box[+A: Type@<u>] {
    pub field value: A;
}

type Sink[-A] {
    pub field accept: (A) -> (:);
}

type Mapper[-In, +Out] {
    pub field run: In -> Out;
}

type Vec[+A, n: Nat] {
    cases {
        pub case Nil <: Vec[A, nat_zero];
        pub case Cons[k: Nat] <: Vec[A, nat_succ(k)] {
            pub field head: A;
            pub field tail: Vec[A, k];
        }
    }
}
