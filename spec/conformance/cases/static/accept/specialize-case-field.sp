type Token {
    pub field code: Int;
    cases {
        pub case End { pub property code: Int = 0; }
        pub case Other;
    }
}
static end: Token = Token.End {};
static other: Token = Token.Other { code: 2 };
static zero: (end.code ~= 0) = refl(0);
