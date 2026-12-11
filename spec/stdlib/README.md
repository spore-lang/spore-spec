# 标准库规约

标准库随工具链供应。基础类型论从公共入口 `builtin` 使用，文件系统接口从 `os` 使用。

## 包、库与模块

每个源文件构成一个模块。`builtin.sp` 的第一阶段声明包括 MLTT 基础类型、`Refined` 和 `Id`。从 `Path` 的声明起是第二阶段的立方接口。只实现第一阶段时可单独供应前段，在同一 `builtin` 模块中保留其声明身份。文件系统路径属于 `os.Path`。[公共入口](builtin.sp)

不写 `import` 时，每个模块默认预加载 `builtin` 内的公开名字（如 `Unit`、`Empty`、`Refined`、`Either`、`Bool`、`false`、`true`、`Nat`、`W`、`Id`、`refl`、`Path`、`path_refl`、`UniquePath`、`squash`、`transport`、`compose`、`function_path_from_pointwise`、`id_induction` 等），但模块名 `builtin` 本身不在作用域中。调用方显式写 `import builtin;` 后才能使用 `builtin.*`（在本地遮蔽同名裸名时尤其有用）；按需写 `import builtin.Path;` 或 `pub import builtin.refl;` 则将该声明绑定或再导出到当前模块。只有标准库的 `builtin` 模块可以声明与理论登记项匹配的 `primitive fn` 或 `primitive static`。普通声明有定义时按定义检查，只有签名时保留实现义务。[模块作用域](../semantics.md#s-container-scope)、[关联函数](../semantics.md#s-associated-function)与[原语规则](../semantics.md#s-primitive)

## MLTT 基础

下表给出 Spore 采用的 Martin-Löf 类型论基础接口。判断在良构上下文中进行，变量从上下文取得类型，依赖类型和项使用避免捕获的代入。若两个已检查类型定义相等，项可按转换规则用于期望类型。宇宙 `Type@<u>`、显式／隐式函数的绑定与应用、零元组类型 `(:)` 与元组构造／投影由语法和类型规则直接解释；库给出具名定义与依赖消去器。形成、构造、消去与计算的写法见下表与[builtin 模块源码](builtin.sp)。

| 类型及其形成 | 构造 | 消去与计算 |
| --- | --- | --- |
| `Type@<u> : Type@<u + 1>` | 第 `u` 层良构类型的项 | 语言内建宇宙形成构造，不通过 `builtin.sp` 原语声明。层级实行非累积政策。 |
| `(x: A) -> B(x)`／`[x: A] -> B(x)`，其中 `A : Type@<u>`、`B : A -> Type@<v>` | `x => t`／`[x] => t`，在 `x : A` 下检查 `t : B(x)` | `f(a) : B(a)` 或 `f[a] : B(a)`。应用抽象时以 `a` 代入 `x`。在已知函数类型下使用函数 η。 |
| `(x: A, : B(x))`，参数同上 | `(a, b)`，其中 `b : B(a)` | 对 `s` 投影得 `s.0 : A`、`s.1 : B(s.0)`，在构造对上分别计算为两个分量。重建使用元组 η。 |
| `(:)`（别名 `Unit`）、`Empty` 均在 `Type@<0>` | `()` 是 `(:)`／`Unit` 的唯一项，`Empty` 的构造子集合为空 | `Unit.ind(C, d, ())` 给出 `d`。对 `x : Empty` 的 `match x {}` 给出 `C(x)`，没有构造子计算分支。 |
| `Either[A, B] : Type@<u \/ v>` | `Left` 携带 A，`Right` 携带 B | `Either.ind` 选中对应分支，用其中的值调用该分支函数。 |
| `Bool`、`Nat` 均在 `Type@<0>` | Bool 的两支给出 `false`、`true`。Nat 用 `Zero` 和 `Succ` | `Bool.ind` 分别返回两端的证明或值。`Nat.ind(C, z, s, Zero)` 给出 `z`，在 `Succ(k)` 上给出 `s(k, Nat.ind(C, z, s, k))`。 |
| `W[A, B] : Type@<u \/ v>`，`B(a)` 是标签 a 的分支索引类型 | `Sup(a, children)`，其中 `children : B(a) -> W[A, B]` | `W.ind(C, step, Sup(a, f))` 给出 `step(a, f, i => W.ind(C, step, f(i)))`。递归只作用于构造子给出的直接子树。 |
| `Id[A, a, b] : Type@<u>`，其中 `a, b: A` | `refl[A, a]: Id[A, a, a]` | `id_induction(C, d, p): C(b, p)`，`id_induction(C, d, refl) ≡ d`。 |

`Type@<u>` 与零元组类型 `(:)` 均为语言内建语法构造；`builtin.Unit` 直接定义为 `pub static Unit: Type@<0> = (:);`。`Id` 与 `refl` 是 `primitive static`，`id_induction` 是 `primitive fn`。Π、Σ 的结果层级均为 `u \/ v`；非依赖函数与二元积取常值族即可。标准环境中的 `Bool`、`false`、`true` 对应本模块的公开定义。`Bool` 用 `match Bool.True {};` 声明[默认匹配](../semantics.md#s-default-match)，布尔条件沿用普通类型的查找和展开规则。表中的 `Succ(k)`、`Sup(a, f)` 是计算规则简记，源码使用具名字段。消去器中的动机 `C` 可依赖被消去的项并位于独立的 Type 层级。[宇宙](../semantics.md#s-universe)与[归纳类型](../semantics.md#s-inductive)

`builtin.Refined[A, P]` 是带有 `value: A` 和 `valid: P(value)` 的普通依赖记录。通过 `.valid` 直接取证据。`A when C` 的证据族通过匹配在 `Unit` 和 `Empty` 之间选择。任意其他类型族 P 可以直接作为 `Refined` 的第二个参数，其可观察的计算数据必须保留。[精化与引入](../semantics.md#s-refinement)

## 路径与相等

第一阶段的 `a ~= b` 形成 `builtin.Id[A, a, b]`。`transport(F, p, v)` 以 `(x, _) => F(x)` 为动机使用 `id_induction`，得出 `F(b)` 的值。反身运输直接归约为 v，因而 `refl` 足以证明 `transport(F, refl, v) ~= v`。`symm`、`compose` 和 `congr_arg` 均由运输定义。`Subsingleton[A]` 表示任意两个 A 的值之间都有 `Id` 证据。[同一类型](../semantics.md#s-id)

第二阶段的 `a ~~ b` 形成 `builtin.Path[A, a, b]`。`path_refl[A, a]` 是常值路径 `@_ => a`，`path_congr_arg` 把函数作用在路径的每个点上，`function_path_from_pointwise` 将逐点路径变成函数路径。`path_symm` 和 `path_compose` 由 `path_transport` 定义。给定 `UniquePath[A]`，`squash(unique, p, q)` 构造 `p ~~ q`。[立方路径](../semantics.md#s-path)

`path_transport`、`path_transport_refl`、`path_induction` 与 `path_induction_refl` 是第二阶段 `coe`、`hcom` 和宇宙 `fhcom` 的原语契约。`path_transport_refl` 与 `path_induction_refl` 给出路径，第一阶段的 `id_induction` 仍在 `refl` 上定义归约。`id_to_path(p)` 和 `path_to_id(p)` 则是两种运输的普通库定义，须显式调用。[builtin 源码](builtin.sp)与[完整立方计算](../open-questions.md#完整立方计算)

## Unix 路径与目录访问

[os.sp](os.sp) 是当前 Unix 路径与目录访问切片的唯一规约定义，装配后以 `os` 模块可见。文件顶层直接属于该模块。

`Byte = Int when byte_range(self)` 依靠 `Bool` 的默认匹配。`Path.is_absolute` 中的 `47` 只匹配列表首元素的 `.value`，无需再次调用 `byte_range`。把该位置改为 `let b` 会得到完整的 `Byte`。[精化模式](../semantics.md#s-refinement-pattern)

| 所有者 | 当前职责 |
| --- | --- |
| 标准库 `os` | 字节路径、纯路径判断与拼接、当前目录读取、目录类型与访问检查，以及自己的 I/O 结果 |
| CLI platform | argv 读取、参数角色与绑定、路由、帮助、交互和进程入口；使用同一个 `os.Path` |
| 应用 | 选择项目目录，初始化、运行、状态查询及业务错误映射 |

`os` 不导入 platform 或应用，`os.Result` 的错误不含 bootstrap 的 Blocked、Unknown 或清理结果。应用在边界处把只读目录访问错误映射为自己的问题。当前没有需要独立归属的 Spore 运行时能力，因此不建立 `sys`。

`Path.bytes` 保留原始 Unix 字节，`Path.from_text` 只做纯 UTF-8 编码。空序列和 NUL 可以存在于路径值中，但文件系统操作拒绝它们；CLI 还可在参数绑定时提前拒绝。路径不是 Unicode 字符串、目录存在性或持续访问权的证明。

已确认 `os.current_dir() -> os.Result[os.Path]`：这是有作用的函数，只读取进程当前目录的绝对字节路径，失败返回 OS 错误；目录打开与检查另做。源码目前只给出待补声明，效果标注与宿主实现尚未供应，不能作为纯函数或已实现接口使用。

已确认 `path.is_absolute() -> Bool` 为实例方法：纯粹判断原始字节是否以 `/` 开头，空路径返回 `false`。源码通过标准 `List` 的首项模式给出正文，尚无类型或运行验证。`os.Path.join(base: os.Path, relative: os.Path) -> os.Path` 是纯函数；调用处保证 base 为绝对路径、relative 为相对路径，只拼接路径，不折叠 `..`、不解析符号链接、不访问文件系统。`join` 目前只有待补声明。

`os.Result[A]` 提供已确认的实例方法 `map[B](transform: A -> B) -> os.Result[B]` 与 `and_then[B](next: A -> os.Result[B]) -> os.Result[B]`。成功时调用一次回调：`map` 把返回值包装为 `Ok`，`and_then` 直接返回下一步结果；失败时均保留同一个错误，不调用回调。回调的作用须传播到调用处，效果多态标注和检查仍待供应。

应用未提供路径时调用 `os.current_dir()`；提供相对路径时使用 `os.current_dir().map(base => os.Path.join(base, supplied))`；绝对路径直接保留，不读取 cwd。随后用 `and_then(os.Directory.open)` 打开目录。bootstrap 在入口显式匹配 `os.Result`，把失败映射为 `Problem.Failed { reason: error.reason }`；路径选择与错误转换不需要 `Path.current` 或 `Result.from_os`。

这个切片是目标规约，不是已交付的标准库包。`encode_utf8`、`canonicalize` 和 `inspect_path` 的 hole、包与导入装配、共享 List 身份、精化证据和效果检查仍须供应。外部调用的失败、目录变化及路径显示也需要实际边界证据；不得用有损文本替换回传给文件系统。现有 spore 实现仓库的旧标准库与本稿分别记录进度。

验收须覆盖：有效 UTF-8 编码、原始非 UTF-8 路径、cwd 与显式相对／绝对路径、符号链接、空路径和 NUL、非目录、权限及读取失败；构造 Path 不访问文件，Directory.open 不创建记录。语法识别不能替代这些真实行为验证。
