# builtin 模块

[builtin.sp](builtin.sp) 定义预加载的公开名字。类型 T 的依赖归纳器统一写作 `T.inductor`，例如 `List.inductor`。每个归纳器的定义与公开说明都在所属类型的正文中。`Type`、函数和元组的绑定与投影由语言提供，零元组类型记号 `(:)` 与值记号 `()` 分别指向库中声明的普通空记录类型 `Unit` 和它的唯一值。[模块作用域](../semantics.md#s-container-scope)

## 普通运算符

[builtin.sp](builtin.sp) 顶层的登记同时给出[分组](../syntax.md#g-precedence)和[调用目标](../semantics.md#s-operator)。表中同一列的二元运算接收两个同类型参数，除法和取余的第二个参数须满足 `Int.NonZero`。空缺表示没有预设候选。

| 符号 | `Int` | `Nat` | `Str` |
| --- | --- | --- | --- |
| 前缀 `-` | `Int.negate` | | |
| `+` | `Int.add` | `Nat.plus` | |
| 中缀 `-` | `Int.subtract` | | |
| `*` | `Int.multiply` | `Nat.multiply` | |
| `/`、`%` | `Int.divide`、`Int.remainder` | | |
| `==` | `Int.same` | `Nat.same` | `Str.same` |
| `!=` | 对 `Int.same` 取反 | 对 `Nat.same` 取反 | 对 `Str.same` 取反 |
| `<`、`<=`、`>`、`>=` | `Int.lt`、`Int.le`、`Int.gt`、`Int.ge` | `Nat.lt`、`Nat.le`、`Nat.gt`、`Nat.ge` | |

`Int` 和 `Nat` 的计算由普通定义与已有原语给出。`Str.same` 是按 Unicode 标量序列比较的原语，见 [D-lit](../semantics.md#d-lit)。[同一作用域里的运算](../conformance/cases/dynamic/ok/operator-values.sp)展示默认选择。[局部登记](../conformance/cases/dynamic/ok/operator-contains.sp)可以直接引用结构字段。

## 整数的分类、加法与比较

`Int.of_nat(n)` 表示 n，`Int.neg_succ(n)` 表示 −(n+1)。`Int.inductor(C, p, q, x)` 按 x 的符号选取 p 或 q，传入的自然数分别为 x 和 −x−1。例如 [−7 的负数分支](../conformance/cases/dynamic/ok/integer-signs.sp)得到 6。更多计算例子见[整数的计算规则](../semantics.md#s-integer-model)。

需要传递上界或下界时可以显式调用以下函数。

| 调用 | h 的类型 | 结果类型 |
| --- | --- | --- |
| `Int.succ_nonneg(x, h)` | `when (x >= 0)` | `when (x + 1 >= 0)` |
| `Int.succ_lt_succ(x, y, h)` | `when (x < y)` | `when (x + 1 < y + 1)` |
| `Int.add_one_le_of_lt(x, y, h)` | `when (x < y)` | `when (x + 1 <= y)` |

[字节与切片边界](../conformance/cases/dynamic/ok/byte-successor.sp)用前两个函数保持字节的两端约束，再用第三个函数将合法下标移到元素右边的切片终点。终点可以等于长度，此时[不能用作下标](../conformance/cases/static/reject/integer-index-endpoint.sp)。

## 整数除法与取余

`Int.is_nonzero(x)` 对零返回 `false`，对其他整数返回 `true`。`Int.NonZero` 持有整数及其非零证据。`Int.divide(x, y)` 和 `Int.remainder(x, y)` 都要求第二个参数满足此约束。商和非负余数按[欧几里得除法](../semantics.md#d-lit)计算。[分支检查和调用示例](../conformance/cases/dynamic/ok/integer-division.sp)

## MLTT 基础

| 类型及其形成 | 构造 | 消去与计算 |
| --- | --- | --- |
| `Unit`（记作 `(:)`）、`Empty` 均在 `Type@<0>` | `()` 是 `(:)`／`Unit` 的唯一项，`Empty` 的构造子集合为空 | `Unit.inductor(C, d, ())` 给出 `d`。对 `x : Empty` 的 `match x {}` 给出 `C(x)`，没有构造子计算分支。 |
| `Either[A, B] : Type@<u \/ v>` | `Left` 携带 A，`Right` 携带 B | `Either.inductor` 选中对应分支，用其中的值调用该分支函数。 |
| `Bool`、`Nat` 均在 `Type@<0>` | Bool 的两支给出 `false`、`true`。Nat 用 `Zero` 和 `Succ` | `Bool.inductor` 分别返回两端的证明或值。`Nat.inductor(C, z, s, Zero)` 给出 `z`，在 `Succ(k)` 上给出 `s(k, Nat.inductor(C, z, s, k))`。 |
| `List[A] : Type@<u>`，其中 `A : Type@<u>` | `Empty {}` 与 `Item { value: x, rest: xs }` | `List.inductor(C, e, step, [])` 得到 `e`。在 `Item` 上把首项、原尾部及尾部的归纳结果传给 `step`。 |
| `W[A, B] : Type@<u \/ v>`，`B(a)` 是标签 a 的分支索引类型 | `Sup(a, children)`，其中 `children : B(a) -> W[A, B]` | `W.inductor(C, step, Sup(a, f))` 给出 `step(a, f, i => W.inductor(C, step, f(i)))`。递归只作用于构造子给出的直接子树。 |
| `Id[A, a, b] : Type@<u>`，其中 `a, b: A` | `refl(a): Id[A, a, a]` | `Id.inductor(C, d, p): C(p)`，`Id.inductor(C, d, Id.refl(a)) ≡ d`。 |

消去器的动机 `C` 可以依赖被消去的值，其宇宙层级单独量化。表中的 `Succ(k)` 和 `Sup(a, f)` 简写对应源码里的具名字段构造。`Bool` 在声明中指定默认模式 `Bool.True {}`，在 `Bool` 下，预加载的字面量 `true` 与 `Bool.True {}` 定义相等，`false` 与 `Bool.False {}` 定义相等。根模式在 `Bool.True` 分支上恒成功，在 `Bool.False` 分支上恒失败。[宇宙](../semantics.md#s-universe)、[归纳类型](../semantics.md#s-inductive)与[默认匹配](../semantics.md#s-default-match)

`List` 是列表字面量、显式构造和 `os.Path.bytes` 共用的归纳族。`List.inductor[A](C, empty, item, xs)` 对原尾部递归一次，`item(x, tail, ih)` 中的归纳假设具有类型 `C(tail)`。空列表的元素类型由调用上下文给出。[列表字面量](../semantics.md#s-list-literals)

`Refined[A, P]` 通过 `value` 和 `valid` 分别保存基础值与类型为 `P(value)` 的证据。证据也可以是程序读取的普通数据。`as super = value;` 提供基础投影和基础模式，`from value;` 在期望该记录时生成 `valid: _`。两者都遵守[普通记录规则](../semantics.md#s-record-projection)。[精化与引入](../semantics.md#s-refinement)

## 同一类型与相等

`builtin` 的相等接口按第一阶段的内涵 MLTT 设计，不预加载立方路径名字。`Id` 是原语类型族。体内的 `Id.refl[A: Type](a: A)` 给出反身证明，模块再导出该成员供 `refl(a)` 调用。`Id.inductor` 实现同一类型的依赖归纳规则（J 规则）。动机 `C[x: A]: (q: Id[A, a, x]) -> Type@<v>` 从 q 的类型取得端点 x。对于任意动机 C 和基例 d，`Id.inductor(C, d, Id.refl(a)) ≡ d` 是定义等式，因此 `Id.refl(d)` 就能证明 `Id.inductor(C, d, Id.refl(a)) ~= d`。`a ~= b` 默认形成 `builtin.Id[A, a, b]`。显式 `import cubical;` 后使用[立方模块](cubical.md)的同一类型和相应操作。[同一类型](../semantics.md#s-id)

`transport(F, p, v)` 以 `[x] => _ => F(x)` 为动机使用 `Id.inductor`，得出 `F(b)` 的值。反身运输直接定义归约为 v，因而 `Id.refl(v)` 足以证明 `transport(F, Id.refl(a), v) ~= v`。`symm`、`compose` 和 `congr_arg` 均由运输定义。`Subsingleton[A]` 表示任意两个 A 的值之间都有 `Id` 证据，`UniqueId[A]` 表示同端点的两条 `Id` 证据之间都有高阶 `Id`；给定 `unique: UniqueId[A]` 后，`squash(unique, p, q)` 用 `unique(p, q)` 构造 `p ~= q`，端点从两份证据推断。

第一阶段以显式公设 `pub axiom fn funext` 提供函数外延性，避免依赖立方内核。第二阶段将 [cubical 模块](cubical.md)迁回 `builtin` 后，`Id` 升级为具备 Kan 结构的立方内核表示，`funext` 保持同一签名并无缝替换为由 `Path` 推导的普通定理。[cubical 接口](cubical.md)与[公设规则](../semantics.md#s-axiom)
