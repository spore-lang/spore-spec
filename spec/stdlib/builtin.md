# builtin 模块

[builtin.sp](builtin.sp) 定义预加载的公开名字。表中的关联函数分别用 `Unit.ind`、`List.ind` 等名字访问。`Type`、函数和元组的绑定与投影由语言提供，库为零元组类型 `(:)` 提供别名 `Unit`。[模块作用域](../semantics.md#s-container-scope)

## MLTT 基础

| 类型及其形成 | 构造 | 消去与计算 |
| --- | --- | --- |
| `(:)`（别名 `Unit`）、`Empty` 均在 `Type@<0>` | `()` 是 `(:)`／`Unit` 的唯一项，`Empty` 的构造子集合为空 | `Unit.ind(C, d, ())` 给出 `d`。对 `x : Empty` 的 `match x {}` 给出 `C(x)`，没有构造子计算分支。 |
| `Either[A, B] : Type@<u \/ v>` | `Left` 携带 A，`Right` 携带 B | `Either.ind` 选中对应分支，用其中的值调用该分支函数。 |
| `Bool`、`Nat` 均在 `Type@<0>` | Bool 的两支给出 `false`、`true`。Nat 用 `Zero` 和 `Succ` | `Bool.ind` 分别返回两端的证明或值。`Nat.ind(C, z, s, Zero)` 给出 `z`，在 `Succ(k)` 上给出 `s(k, Nat.ind(C, z, s, k))`。 |
| `List[A] : Type@<u>`，其中 `A : Type@<u>` | `Empty {}` 与 `Item { value: x, rest: xs }` | `List.ind(C, e, step, [])` 得到 `e`。在 `Item` 上把首项、原尾部及尾部的归纳结果传给 `step`。 |
| `W[A, B] : Type@<u \/ v>`，`B(a)` 是标签 a 的分支索引类型 | `Sup(a, children)`，其中 `children : B(a) -> W[A, B]` | `W.ind(C, step, Sup(a, f))` 给出 `step(a, f, i => W.ind(C, step, f(i)))`。递归只作用于构造子给出的直接子树。 |
| `Id[A, a, b] : Type@<u>`，其中 `a, b: A` | `refl[A, a]: Id[A, a, a]` | `id_induction(C, d, p): C(b, p)`，`id_induction(C, d, refl) ≡ d`。 |

消去器的动机 `C` 可以依赖被消去的值，其宇宙层级单独量化。表中的 `Succ(k)` 和 `Sup(a, f)` 简写对应源码里的具名字段构造。`Bool` 在声明中指定默认模式 `Bool.True {}`，`true` 与 `false` 都是库定义。[宇宙](../semantics.md#s-universe)、[归纳类型](../semantics.md#s-inductive)与[默认匹配](../semantics.md#s-default-match)

`List` 是列表字面量、显式构造和 `os.Path.bytes` 共用的归纳族。`List.ind[A](C, empty, item, xs)` 对原尾部递归一次，`item(x, tail, ih)` 中的归纳假设具有类型 `C(tail)`。空列表的元素类型由调用上下文给出。[列表字面量](../semantics.md#s-list-literals)

`Refined[A, P]` 通过 `value` 和 `valid` 分别保存基础值与类型为 `P(value)` 的证据。证据也可以是程序读取的普通数据。[精化与引入](../semantics.md#s-refinement)

## 路径与相等

模块开头至 `Path` 声明之前提供第一阶段的接口。`Id` 和 `refl` 是原语值，`id_induction` 是原语函数。第一阶段的 `a ~= b` 形成 `builtin.Id[A, a, b]`。`transport(F, p, v)` 以 `(x, _) => F(x)` 为动机使用 `id_induction`，得出 `F(b)` 的值。反身运输直接归约为 v，因而 `refl` 足以证明 `transport(F, refl, v) ~= v`。`symm`、`compose` 和 `congr_arg` 均由运输定义。`Subsingleton[A]` 表示任意两个 A 的值之间都有 `Id` 证据。[同一类型](../semantics.md#s-id)

第二阶段的 `a ~~ b` 形成 `builtin.Path[A, a, b]`。`path_refl[A, a]` 是常值路径 `@_ => a`，`path_congr_arg` 把函数作用在路径的每个点上，`function_path_from_pointwise` 将逐点路径变成函数路径。`path_symm` 和 `path_compose` 由 `path_transport` 定义。给定 `UniquePath[A]`，`squash(unique, p, q)` 构造 `p ~~ q`。[立方路径](../semantics.md#s-path)

`path_transport`、`path_transport_refl`、`path_induction` 与 `path_induction_refl` 是第二阶段 `coe`、`hcom` 和宇宙 `fhcom` 的原语契约。`path_transport_refl` 与 `path_induction_refl` 给出路径，第一阶段的 `id_induction` 仍在 `refl` 上定义归约。`id_to_path(p)` 和 `path_to_id(p)` 则是两种运输的普通库定义，须显式调用。[builtin 源码](builtin.sp)与[完整立方计算](../open-questions.md#完整立方计算)
