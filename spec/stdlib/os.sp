## Unix 字节路径和只读目录访问。显式 `import os;` 后可使用路径、操作结果和目录接口。

## 取值从 0 到 255（含两端）的整数，用来保存原始路径字节。
@doc.group("字节路径")
pub static Byte = Int when byte_range(self);

fn byte_range(value: Int) -> Bool {
    if value >= 0, value < 256 { true } else { false }
}

## 按原样保存 Unix 路径字节。直接构造此值只记录字节，目标可以尚不存在。
@doc.group("字节路径")
pub type Path {
    ## 路径的原始字节序列，可包含非 UTF-8 字节、NUL 或空序列。
    pub field bytes: List[Byte];

    ## 将文本按 UTF-8 编码为路径，保留空串和 NUL。
    pub fn from_text(text: Str) -> Path {
        Path { bytes: encode_utf8(text) }
    }

    ## 首字节为斜杠（47）时返回 `true`，空路径返回 `false`。
    @doc.example("os-path-bytes#empty_absolute")
    @doc.example("os-path-bytes#slash_absolute")
    @doc.example("os-path-bytes#byte_relative")
    pub method is_absolute() -> Bool {
        match self.bytes {
            List[Byte].Item { value: 47, rest: _ } => true,
            _ => false
        }
    }

    ## 在绝对基路径后拼接相对路径。相对路径为空时返回基路径。
    ##
    ## 只在边界缺少斜杠时补一个。例如 `/a/` 与 `../b` 拼成 `/a/../b`。
    ## 不解析 `..`，也不检查目标是否存在。需要验证目录时使用 `os.Directory.open`。
    @doc.example("os-path-bytes#empty_relative")
    @doc.example("os-path-bytes#missing_slash")
    @doc.example("os-path-bytes#raw")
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

## 记录一次文件系统操作的失败原因。
@doc.group("结果与错误")
pub type Error {
    ## 供调用方报告的失败说明。
    pub field reason: Str;
}

## 只读文件系统操作的结果，成功时携带值，失败时携带 `Error`。
@doc.group("结果与错误")
pub type Result[Value: Type] {
    cases {
        ## 操作成功，保存返回值。
        pub case Ok {
            ## 成功分支的返回值。
            pub field value: Value;
        }
        ## 操作失败，保存对应的错误。
        pub case Err {
            ## 导致本次操作失败的错误。
            pub field error: Error;
        }
    }

    ## 成功时调用 `transform` 一次并将结果包装为 `Ok`。失败时传递原错误并跳过回调。
    ## 如果回调本身返回 `Result`，使用 `os.Result.and_then` 可以避免嵌套。
    @doc.example("os-result-branches#mapped")
    @doc.example("os-result-branches#mapped_error")
    pub method map[Next: Type](transform: Value -> Next) -> Result[Next] {
        match self {
            Result[Value].Ok { value: let value } => Result[Next].Ok { value: transform(value) },
            Result[Value].Err { error: let error } => Result[Next].Err { error: error }
        }
    }

    ## 成功时调用 `next` 一次并直接返回其 `Result`。失败时传递原错误并跳过回调。
    @doc.example("os-result-branches#chained")
    @doc.example("os-result-branches#chained_error")
    pub method and_then[Next: Type](next: Value -> Result[Next]) -> Result[Next] {
        match self {
            Result[Value].Ok { value: let value } => next(value),
            Result[Value].Err { error: let error } => Result[Next].Err { error: error }
        }
    }
}

## 从宿主读取进程当前目录，成功时返回绝对字节路径，读取失败时返回 `Err`。
@doc.group("目录访问")
pub fn current_dir() -> Result[Path];

## 记录一次对指定路径的观察，结果通过类型参数与该路径关联。
@doc.group("目录访问")
pub type PathInfo[path: Path] {
    cases {
        ## 目标是目录，同时记录检查时观察到的两项访问权限。
        pub case Directory {
            ## 检查时该目录是否可读。
            pub field readable: Bool;
            ## 检查时是否可以通过该目录查找其中的名字。
            pub field searchable: Bool;
        }
        ## 检查时目标存在，且属于目录以外的类型。
        pub case Other;
    }
}

## 保存通过可读和可搜索检查的目录路径。后续访问仍可能失败。
@doc.group("目录访问")
pub type Directory {
    ## 本次检查所得的绝对规范路径。
    pub field path: Path;

    ## 解析相对路径并跟随符号链接，检查目标是可读、可搜索的目录。成功时返回目录，解析或检查失败时返回 `Err`。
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
