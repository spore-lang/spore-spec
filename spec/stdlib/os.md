# os 模块

[os.sp](os.sp) 定义 Unix 路径及只读目录访问接口。调用方通过 `import os;` 使用模块。`os.Path` 保存 `List[os.Byte]`，其中 `Byte` 是取值范围为 0 到 255 的整数精化。构造 `Path` 保留原始字节，包括非 UTF-8、NUL 和空序列。[列表定义](builtin.sp)与[精化模式](../semantics.md#s-refinement-pattern)

## D-os-path

`path.is_absolute()` 在首字节为 `/`（47）时返回 `true`，空路径返回 `false`。`os.Path.join(base, relative)` 的调用者提供绝对基路径和相对路径。若相对路径为空，返回 `base`。否则保留两段原始字节，仅在基路径末尾缺少 `/` 时补一个。

两种操作只读字节列表。例如将 `/a/` 与 `../b` 拼接得到 `/a/../b`。已有的重复斜杠、非 UTF-8 字节和 NUL 均保留到结果中。[字节级符合性案例](../conformance/cases/dynamic/ok/os-path-bytes.sp)

## D-os-result

`Ok(value).map(f)` 调用一次 `f(value)` 并把结果包装为 `Ok`。`Ok(value).and_then(f)` 也调用一次回调，直接返回其 `Result`。两者对 `Err` 都原样传递错误，跳过回调。回调被调用时，其作用传播到调用者。[结果分支案例](../conformance/cases/dynamic/ok/os-result-branches.sp)

## 宿主操作与待补定义

`os.Path.from_text(text)` 以 UTF-8 编码 Unicode 标量，保留顺序、空串和 NUL。

`os.current_dir()` 读取进程当前目录，返回 `Result[os.Path]`，成功时路径为绝对字节路径。`os.Directory.open(path)` 先按当前目录解析相对路径并跟随符号链接，再检查目标的类型、可读和可搜索权限。返回的 `Directory.path` 是检查时的绝对规范路径，后续访问仍可能失败。

`current_dir` 读取失败时返回 `Err`。`Directory.open` 遇到空路径、NUL、缺失目标、循环链接、非目录、不可搜索的父目录、权限或读取失败时返回 `Err`。它按字节解析给定路径，跳过 shell 展开，整个过程只读文件系统。非 UTF-8 字节是合法的 Unix 路径数据。目录变化和权限变化须在真实宿主上验证。

源码给出了路径拼接、结果分支和打开目录的控制流。`encode_utf8` 是纯编码的待补定义；`current_dir`、`canonicalize`、`inspect_path` 需要宿主提供实现。`inspect_path(target)` 成功时返回 `PathInfo[target]`，将观察绑定到被检查的路径。包的装配以及 I/O 和回调的效果检查仍待实现。[声明完整性](../semantics.md#s-definition-completeness)
