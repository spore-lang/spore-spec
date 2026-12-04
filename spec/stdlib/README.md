# 标准库规约

标准库随工具链供应。基础类型论从公共入口 `builtin` 使用，文件系统接口从 `os` 使用。

## 包、库与模块

每个源文件构成一个模块。`builtin.sp` 定义 MLTT 的共同基础，并公开子模块 `builtin.eq`、`builtin.path`。两个子模块分别声明类型族 `Eq`、`Path`，根模块用 `pub import` 将原声明导出为 `builtin.Eq` 和 `builtin.Path`。命题相等的反身证明写作 `eq.refl(a)`，常值路径写作 `path.refl[A, a]`。文件系统路径仍由 `os.Path` 定义。[公共入口](builtin.sp)、[命题相等](builtin/eq.sp)与[立方路径](builtin/path.sp)

调用方写 `import builtin.eq;` 和 `import builtin.path;` 后，可用 `eq.transport`、`path.transport` 或 `eq.compose`、`path.compose` 选择对应的模块函数。`builtin.path` 在本文件导入 `builtin.eq.Eq` 以声明桥接函数，`builtin.eq` 可以独立于路径检查。只有标准库的 `builtin` 模块及其子模块可以声明与理论登记项匹配的 `primitive fn` 或 `primitive static`。普通声明有定义时按定义检查，只有签名时保留实现义务。[关联函数与接收者](../semantics.md#s-associated-function)与[原语规则](../semantics.md#s-primitive)

## MLTT 基础

下表给出 Spore 采用的 Martin-Löf 类型论基础接口。判断在良构上下文中进行，变量从上下文取得类型，依赖类型和项使用避免捕获的代入。若两个已检查类型定义相等，项可按转换规则用于期望类型。宇宙规则、函数的绑定与应用、元组构造与投影由语法和类型规则解释。库用这些形式给出具名定义与依赖消去器。形成、构造、消去与计算的写法可对照《同伦类型论》附录 A。[builtin 模块源码](builtin.sp)、[共同 Type 核心](../../../spore-lab/docs/type-core.md)与[HoTT Book](https://homotopytypetheory.org/book/)

| 类型及其形成 | 构造 | 消去与计算 |
| --- | --- | --- |
| `Type@<u> : Type@<u + 1>` | 第 `u` 层良构类型的项 | 类型项可用作参数或类型族的值。层级实行非累积政策。 |
| `Pi[A, B]`，其中 `A : Type@<u>`、`B : A -> Type@<v>` | `x => t`，在 `x : A` 下检查 `t : B(x)` | `f(a) : B(a)`。应用抽象时以 `a` 代入 `x`。在已知函数类型下使用函数 η。 |
| `Sigma[A, B]`，参数同上 | `(a, b)`，其中 `b : B(a)` | 对 `s` 投影得 `s.0 : A`、`s.1 : B(s.0)`，在构造对上分别计算为两个分量。`Sigma.ind(C, at_pair, (a, b))` 给出 `at_pair(a, b)`。重建使用元组 η。 |
| `Unit`、`Empty` 均在 `Type@<0>` | `()` 是 Unit 的唯一项，Empty 的构造子集合为空 | `Unit.ind(C, d, ())` 给出 `d`。对 `x : Empty` 的 `match x {}` 给出 `C(x)`，没有构造子计算分支。 |
| `Either[A, B] : Type@<u \/ v>` | `Left` 携带 A，`Right` 携带 B | `Either.ind` 选中对应分支，用其中的值调用该分支函数。 |
| `Bool`、`Nat` 均在 `Type@<0>` | Bool 的两支给出 `false`、`true`。Nat 用 `Zero` 和 `Succ` | `Bool.ind` 分别返回两端的证明或值。`Nat.ind(C, z, s, Zero)` 给出 `z`，在 `Succ(k)` 上给出 `s(k, Nat.ind(C, z, s, k))`。 |
| `W[A, B] : Type@<u \/ v>`，`B(a)` 是标签 a 的分支索引类型 | `Sup(a, children)`，其中 `children : B(a) -> W[A, B]` | `W.ind(C, step, Sup(a, f))` 给出 `step(a, f, i => W.ind(C, step, f(i)))`。递归只作用于构造子给出的直接子树。 |
| `Path[A, a, b] : Type@<u>` 承担 Type 中的同一性 | `path.refl[A, a]` 是常值路径，更一般的路径由满足端点的维度抽象给出 | `path.J(C, base, p) : C(b, p)`。反身计算由 `path.J_refl` 给出同一类型中的路径，严格的 J-β 仍待实际用例决定。 |

源码用 `primitive static` 把 `Type` 和 `Unit` 绑定到宇宙和零元组的核心规则。Π、Σ 的结果层级均为 `u \/ v`。非依赖函数与二元积取常值族即可。`Sigma` 采用带依赖字段的二元组，现有核心的元组编码以 Unit 结束。标准环境中的 Bool、false、true 对应本模块的公开定义，布尔分支使用 `match`。表中的 `Succ(k)`、`Sup(a, f)` 是计算规则简记，源码使用具名字段。消去器中的动机 `C` 可依赖被消去的项并位于独立的 Type 层级。分层 Prop 的一般闭包与消去另行规定。[宇宙](../semantics.md#s-universe)与[归纳类型](../semantics.md#s-inductive)

## 相等与路径

命题相等（propositional equality）的类型族写作 `Eq`。三个 Eq 原语分别用于形成、引入和消去。给定 `a, b : A`，`Eq[A, a, b]` 形成命题，`eq.refl(a)` 证明 `Eq[A, a, a]`。给定反身基例 `base: C(a, eq.refl(a))` 和 `h: Eq[A, a, b]`，`eq.recursor(base, h)` 给出 `C(b, h)`。隐式动机 C 可以依赖终点和相等证据，结果落在 `Prop@<v>`。要指定动机，写 `eq.recursor[A, a, b, C](base, h)`。[完整签名](builtin/eq.sp)与[命题消去规则](../semantics.md#s-eq-recursor)

公开名字用全称 `eq.recursor`。*Recursor* 指消去器，这里是固定起点、只消去到 Prop 的 J。短名 `rec` 留给递归绑定。在 Lab 的 `rec { ... }` 中，它读作 *recursive*，整组称为 *recursive bindings*，组内定义可以相互引用。该绑定语法目前由 Lab 实验支持，正式文法仍将 `rec` 识别为普通标识符。[Lab 的双节点环](../../../spore-lab/examples/recursive-values/rec-ring.sp)与[正式文法](../grammar/spore.ohm)

对隐式命题族 `P: A -> Prop@<v>`，`eq.transport(h, pa)` 将 `pa: P(a)` 搬到 `P(b)`。库定义为 `eq.recursor[A, a, b, (x, _) => P(x)](pa, h)`。调用者可以写 `eq.transport[A, a, b, P](h, pa)` 指定替换位置。对称、组合与函数合同分别由 `eq.symm`、`eq.compose`、`eq.congr_arg` 提供。[命题替换与各个证明](../open-questions.md#eq-的命题替换)

`path.to_eq` 单独登记为临时桥接原语。它把 `p: Path[A, a, b]` 显式送到 `Eq[A, a, b]`，接收者写法为 `p.to_eq()`。目标记号 `a ~= b` 和 `a ~~ b` 分别指向 `builtin.Eq` 和 `builtin.Path`，`==` 按普通运算符解析。[Eq 的赋型规则](../semantics.md#s-eq)与[桥接和截断的候选实现](../open-questions.md#用-path-替换原语)

`path.J` 的函数体在依赖对 `(x, q)` 上运输，`q` 的类型是 `Path[A, a, x]`。给定 `p`，维度 `i` 对应 `(p@i, @j => p@(i & j))`，从 `(a, path.refl)` 走到 `(b, p)`。当 `p = path.refl` 时这是常值路径，因此在该对上应用 `path.transport_refl` 就得到 `path.J_refl`。完整的立方计算还须实现两项契约，即 Type 族上的 `path.transport` 及其反身运输的路径证明 `path.transport_refl`。两项目前只有签名。[路径操作的定义](builtin/path.sp)、[结构维度的计算规则](../dimensions.md)与[Kan 规则的选择](../open-questions.md#完整立方计算)

## Unix 路径与目录访问

[os.sp](os.sp) 是当前 Unix 路径与目录访问切片的唯一规约定义，装配后以 `os` 模块可见。文件顶层直接属于该模块。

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
