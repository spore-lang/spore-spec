module api {
    pub type@<u> Box[A: Type@<u>] {
        pub static Element: Type@<u> = A;
    }
}

static high: Type@<1> = List[api.Box[Type@<0>].Element];
static low: Type@<0> = List[api.Box[Int].Element];
