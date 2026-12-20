module fs {
    pub type Directory;
    pub type Result[A: Type] {
        cases {
            case Ok { pub field value: A; }
            case Err;
        }
        pub method and_then[B: Type](f: A -> Result[B]) -> Result[B] {
            match self {
                Result[A].Ok { value: let x } => f(x),
                Result[A].Err {} => Result[B].Err {},
            }
        }
    }
    fn open_text(text: Str) -> Result[Directory] { Result[Directory].Ok { value: Directory {} } }
    fn open_code(code: Int) -> Result[Directory] { Result[Directory].Ok { value: Directory {} } }
    pub overload open_dir { open_text; open_code; }
}

fn invalid(result: fs.Result[Str]) -> fs.Result[fs.Directory] {
    result.and_then(fs.open_dir)
}
