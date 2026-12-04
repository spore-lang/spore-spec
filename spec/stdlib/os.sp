# 本文件是标准库的 os 模块。os.Path 表示 Unix 文件系统路径。
# 模块使用标准 List 和基础类型 Int / Str / Bool，不依赖 CLI platform 或 bootstrap。
# @{} 是尚未供应的实现，调用旁的注释标识其契约；本稿尚未通过类型、效果或真实 I/O 验证。

pub static Byte = Int when byte_range(self);

fn byte_range(value: Int) -> Bool {
    if value >= 0, value < 256 { true } else { false }
}

# Path 保存原始字节；构造不读取文件系统，也不证明路径有效或目标存在。
pub type Path {
    pub field bytes: List[Byte];

    pub fn from_text(text: Str) -> Path {
        # 纯、全定义、确定的 UTF-8 编码；保留 NUL、空串和标量顺序，不规范化。
        let bytes: List[Byte] = @{}(text); # encode_utf8
        Path { bytes: bytes }
    }

    # Unix 绝对路径以 /（字节 47）开头；判定不读取文件系统。
    pub method is_absolute() -> Bool {
        match self.bytes {
            List[Byte].Item { value: 47, rest: _ } => true,
            _ => false
        }
    }

    # 纯路径拼接；调用处保证 base 为绝对路径、relative 为相对路径。
    # 不折叠 ..、不解析符号链接、不访问文件系统；实现尚待供应。
    pub fn join(base: Path, relative: Path) -> Path;
}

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

# 已确认的有作用接口：读取进程当前目录的绝对字节路径，失败返回 OS 错误。
# 这里只声明契约；效果标注与宿主实现尚待供应，不以此声明声称纯性或可运行性。
# 不打开目录、不检查目录访问能力、不改变 cwd。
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
        # 按 Unix cwd 解析相对路径，跟随符号链接，保留原始字节，返回绝对规范路径。
        # 空路径、NUL、不存在、循环链接、不可搜索的父目录或 I/O 故障均为 Err。
        # 不创建文件或目录、不改变 cwd、不按 shell 展开；非 UTF-8 字节本身不是错误。
        let canonical: Result[Path] = @{}(path); # canonicalize
        canonical.and_then(target => {
            # 读取 target 对应的类型及当前访问能力；故障为 Err，不将失败猜成 Other。
            let observed: Result[PathInfo[target]] = @{}(target); # inspect_path
            observed.and_then(info => match info {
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
