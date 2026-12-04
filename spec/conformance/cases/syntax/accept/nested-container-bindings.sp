module Outer {
    pub type T {
        pub module Inner {
            pub type Token;
            pub static answer: Int = 42;
            pub fn get() -> Int { answer }
        }
    }
}
static answer = Outer.T.Inner.get();
