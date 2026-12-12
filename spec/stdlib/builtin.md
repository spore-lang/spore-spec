# builtin 模块

[builtin.sp](builtin.sp) 定义预加载的公开名字。类型 T 的依赖归纳器统一写作 `T.inductor`，例如 `List.inductor`。`Type`、函数和元组的绑定与投影由语言提供，库为零元组类型 `(:)` 提供别名 `Unit`。[模块作用域](../semantics.md#s-container-scope)

## MLTT 基础

| 类型及其形成 | 构造 | 消去与计算 |
| --- | --- | --- |
| `(:)`（别名 `Unit`）、`Empty` 均在 `Type@<0>` | `()` 是 `(:)`／`Unit` 的唯一项，`Empty` 的构造子集合为空 | `Unit.inductor(C, d, ())` 给出 `d`。对 `x : Empty` 的 `match x {}` 给出 `C(x)`，没有构造子计算分支。 |
| `Either[A, B] : Type@<u \/ v>` | `Left` 携带 A，`Right` 携带 B | `Either.inductor` 选中对应分支，用其中的值调用该分支函数。 |
| `Bool`、`Nat` 均在 `Type@<0>` | Bool 的两支给出 `false`、`true`。Nat 用 `Zero` 和 `Succ` | `Bool.inductor` 分别返回两端的证明或值。`Nat.inductor(C, z, s, Zero)` 给出 `z`，在 `Succ(k)` 上给出 `s(k, Nat.inductor(C, z, s, k))`。 |
| `List[A] : Type@<u>`，其中 `A : Type@<u>` | `Empty {}` 与 `Item { value: x, rest: xs }` | `List.inductor(C, e, step, [])` 得到 `e`。在 `Item` 上把首项、原尾部及尾部的归纳结果传给 `step`。 |
| `W[A, B] : Type@<u \/ v>`，`B(a)` 是标签 a 的分支索引类型 | `Sup(a, children)`，其中 `children : B(a) -> W[A, B]` | `W.inductor(C, step, Sup(a, f))` 给出 `step(a, f, i => W.inductor(C, step, f(i)))`。递归只作用于构造子给出的直接子树。 |
| `Path[A, a, b] : Type@<u>` 承担全语言唯一的同一性 | `builtin.refl[A, a]` 是常值路径，一般路径由满足端点的维度抽象给出 | `builtin.Path.inductor(C, base, p) : C(b, p)`。`builtin.Path.inductor_refl(C, base)` 给出从 `Path.inductor(C, base, refl)` 到 `base` 的路径。同端点路径的唯一性要求 `builtin.UniquePath[A]` 并由 `builtin.squash` 给出路径，不进入定义相等。 |

消去器的动机 `C` 可以依赖被消去的值，其宇宙层级单独量化。表中的 `Succ(k)` 和 `Sup(a, f)` 简写对应源码里的具名字段构造。`Bool` 在声明中指定默认模式 `Bool.True {}`，`true` 与 `false` 都是库定义。[宇宙](../semantics.md#s-universe)、[归纳类型](../semantics.md#s-inductive)与[默认匹配](../semantics.md#s-default-match)

`List` 是列表字面量、显式构造和 `os.Path.bytes` 共用的归纳族。`List.inductor[A](C, empty, item, xs)` 对原尾部递归一次，`item(x, tail, ih)` 中的归纳假设具有类型 `C(tail)`。空列表的元素类型由调用上下文给出。[列表字面量](../semantics.md#s-list-literals)

`Refined[A, P]` 通过 `value` 和 `valid` 分别保存基础值与类型为 `P(value)` 的证据。证据也可以是程序读取的普通数据。[精化与引入](../semantics.md#s-refinement)

## 路径与相等

| 操作 | 定义或计算契约 |
| --- | --- |
| `Path`、`refl` | `Path[A, a, b]` 是带端点边界的维度函数，`refl[A, a]` 是取常值 `a` 的路径。 |
| `congr_arg`、`funext` | 前者沿函数映射一条路径，后者将逐点路径组成依赖函数之间的路径。两者均有维度抽象定义。 |
| `symm`、`compose` | `symm` 沿给定路径运输常值路径，`compose(p, q)` 在族 `x => Path[A, a, x]` 中沿 `q` 运输 `p`。 |
| `Subsingleton`、`UniquePath`、`squash` | `Subsingleton[A]` 连接 A 的任意两项。`UniquePath[A]` 连接同端点的任意两条路径，`squash` 将这份证据应用于具体的 `p` 与 `q`。 |
| `transport`、`Path.inductor` | 理论原语。`transport` 沿路径在给定类型族中运输值，`Path.inductor` 的动机还可依赖路径本身。 |
| `transport_refl`、`Path.inductor_refl` | 理论原语。分别给出反身路径上计算结果与起点值之间的路径。需要这两条计算律的程序显式使用对应证明。 |

原语的签名以源码为准，内核的 Cartesian Kan 契约及路径的判等边界见 [S-primitive](../semantics.md#s-primitive)、[S-path](../semantics.md#s-path) 与[结构维度](../dimensions.md)。
