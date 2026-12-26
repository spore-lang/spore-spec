module api {
    pub type@<u> Box[A: Type@<u>] {
        pub static Element: Type@<u> = A;
    }
}

static wrong: Type@<0> = List[api.Box[Type@<0>].Element];
