module fs {
    pub type FileRead;
    pub type Path { pub field raw: Str; }
    pub type Directory { pub field path: Path; }
    pub type Result[A: Type] {
        cases {
            case Ok { pub field value: A; }
            case Err;
        }
        pub method and_then[B: Type](f: A ~> Result[B]) ~> Result[B] {
            match self {
                Result[A].Ok { value: let x } => f(x),
                Result[A].Err {} => Result[B].Err {},
            }
        }
    }
    pub fn open_path(handle: FileRead, path: Path) ~> Result[Directory] {
        Result[Directory].Ok { value: Directory { path: path } }
    }
    fn open_text(handle: FileRead, text: Str) ~> Result[Directory] {
        open_path(handle, Path { raw: text })
    }
    pub overload open_dir { open_path; open_text; }
}

fn from_path(handle: fs.FileRead, path: fs.Path) ~> fs.Result[fs.Directory] {
    fs.open_dir(handle, path)
}
fn current(handle: fs.FileRead) ~> fs.Result[fs.Directory] {
    fs.open_dir(handle, ".")
}
fn configured(handle: fs.FileRead, result: fs.Result[Str]) ~> fs.Result[fs.Directory] {
    result.and_then(text => fs.open_dir(handle, text))
}
