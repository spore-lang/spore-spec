module Outer {
    pub module Inner {
        pub type T {
            pub type Token;
            pub static answer: Int = 42;
            pub fn get() -> Int { answer }
        }
    }
}
static answer = Outer.Inner.T.get();
