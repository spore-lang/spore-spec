# Unix 路径保存原始字节。文本编码和文件系统访问所需的外部定义见 os.md。

pub static Byte = Int when byte_range(self);

fn byte_range(value: Int) -> Bool {
    if value >= 0, value < 256 { true } else { false }
}

# Path 保存原始字节；构造不读取文件系统，也不证明路径有效或目标存在。
pub type Path {
    pub field bytes: List[Byte];

    pub fn from_text(text: Str) -> Path {
        Path { bytes: encode_utf8(text) }
    }

    # Unix 绝对路径以 /（字节 47）开头；判定不读取文件系统。
    pub method is_absolute() -> Bool {
        match self.bytes {
            List[Byte].Item { value: 47, rest: _ } => true,
            _ => false
        }
    }

    # 调用者提供绝对的 base 和相对的 relative。
    pub fn join(base: Path, relative: Path) -> Path {
        match relative.bytes {
            List[Byte].Empty {} => base,
            _ => Path {
                bytes: List.inductor[Byte](xs => List[Byte], relative.bytes, join_byte, base.bytes)
            }
        }
    }
}

# 仅在 base 的末字节与 relative 之间补缺少的斜杠。
fn join_byte(byte: Byte, tail: List[Byte], joined: List[Byte]) -> List[Byte] {
    let rest: List[Byte] = match (tail, byte) {
        (List[Byte].Empty {}, 47) => joined,
        (List[Byte].Empty {}, _) => List[Byte].Item { value: 47, rest: joined },
        _ => joined
    };
    List[Byte].Item { value: byte, rest: rest }
}

fn encode_utf8(text: Str) -> List[Byte];

pub type Error {
    pub field reason: Str;
}

pub type Result[Value: Type] {
    cases {
        pub case Ok { pub field value: Value; }
        pub case Err { pub field error: Error; }
    }

    pub method map[Next: Type](transform: Value -> Next) -> Result[Next] {
        match self {
            Result[Value].Ok { value: let value } => Result[Next].Ok { value: transform(value) },
            Result[Value].Err { error: let error } => Result[Next].Err { error: error }
        }
    }

    pub method and_then[Next: Type](next: Value -> Result[Next]) -> Result[Next] {
        match self {
            Result[Value].Ok { value: let value } => next(value),
            Result[Value].Err { error: let error } => Result[Next].Err { error: error }
        }
    }
}

# 读取当前目录的绝对字节路径。
pub fn current_dir() -> Result[Path];

pub type PathInfo[path: Path] {
    cases {
        pub case Directory { pub field readable: Bool; pub field searchable: Bool; }
        pub case Other;
    }
}

# 保存检查时的规范路径；不持有目录句柄或永久权限证明，之后每次访问仍可失败。
pub type Directory {
    pub field path: Path;

    pub fn open(path: Path) -> Result[Directory] {
        canonicalize(path).and_then(target => {
            inspect_path(target).and_then(info => match info {
                PathInfo[target].Directory { readable: let readable, searchable: let searchable } =>
                    if readable, searchable {
                        Result[Directory].Ok { value: Directory { path: target } }
                    } else {
                        Result[Directory].Err { error: Error { reason: "Directory is inaccessible" } }
                    },
                PathInfo[target].Other {} =>
                    Result[Directory].Err { error: Error { reason: "Path is not a directory" } }
            })
        })
    }
}

fn canonicalize(path: Path) -> Result[Path];
fn inspect_path(target: Path) -> Result[PathInfo[target]];
