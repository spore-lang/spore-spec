# cubical 模块

[cubical.sp](cubical.sp) 定义第二阶段的实验性 Cartesian-Minimal 立方路径与独立立方同一类型接口。该模块**不默认预加载**，调用方须显式写 `import cubical;`，引入后在当前模块作用域中覆盖 [builtin 模块](builtin.md) 的 `Id`、`refl`、`transport`、`symm`、`compose`、`congr_arg`、`Subsingleton`、`UniqueId`、`squash`、`funext` 与 `~=` 绑定。本模块当前作为实验特性演进，未来进入第二阶段完整立方内核后将整体迁回 [builtin 模块](builtin.md)。[模块作用域](../semantics.md#s-container-scope)

## 立方路径与 Kan 契约

`Path` 在 `cubical.sp` 中声明为原语类型族。`a ~~ b` 固定形成 `cubical.Path[A, a, b]`，展开为 `@i -> A@[i = 0 => a, i = 1 => b]`。`Path.refl[A: Type](a: A)` 用普通函数体给出常值路径 `@_ => a`，`path_congr_arg` 把函数作用在路径的每个点上，`function_path_from_pointwise` 将逐点路径提升为函数路径。`path_symm` 和 `path_compose` 由 `path_transport` 定义。给定 `UniquePath[A]`，`path_squash(unique, p, q)` 构造 `p ~~ q`。[立方路径](../semantics.md#s-path)

`path_transport`、`path_transport_refl`、`Path.inductor` 与 `Path.inductor_refl` 是 `coe`、`hcom` 和宇宙 `fhcom` 的原语契约。动机 `C[x: A]: (q: Path[A, a, x]) -> Type@<v>` 从 q 的类型取得端点 x。在一般动机 C 和基例 d 上，`Path.inductor_refl(C, d)` 给出路径 `Path.inductor(C, d, Path.refl(a)) ~~ d`。当左端按定义归约到 d 时，`Path.refl(d)` 也能见证这两个端点相等。`path_transport_refl` 给出反身运输的对应路径。[完整立方计算](../open-questions.md#完整立方计算)

## 独立立方 Id 与向 builtin 的迁移

`cubical` 内提供一套与 [builtin](builtin.md#同一类型与相等) 签名完全一致的独立同一类型族：`Id`、`Id.refl`（再导出为 `cubical.refl`）、`Id.inductor`、`transport`、`symm`、`compose`、`congr_arg`、`Subsingleton`、`UniqueId`、`squash` 与 `funext`。区别在于：

- `cubical.Id` 在维度上下文中具备 Kan 结构（例如带面信息的 Swan 表示），既保持 `Id.inductor(motive, base, Id.refl(a)) ≡ base` 的定义计算，又允许沿 `Path` 运输 `Id` 族。
- `id_to_path` 与 `path_to_id` 是 `cubical.Id` 与 `cubical.Path` 之间的显式库函数，分别由 `Id` 运输与沿路径运输 `Id` 族定义，互为逐点逆。
- `cubical.funext` 是由 `function_path_from_pointwise`、`id_to_path` 与 `path_to_id` 证明的普通定理，不再依赖公设，且与 `builtin.funext` 保持相同签名。

[cubical.sp](cubical.sp) 内部直接写本模块的 `Id[A, a, b]`。在导入 `cubical` 的模块中，`a ~= b` 使用 `cubical.Id`。要同时引用第一阶段的同一类型，须导入 `builtin` 并写限定名 `builtin.Id`。迁回完成后，`cubical.Id` 与 `cubical.funext` 将分别无缝替换 `builtin` 第一阶段的纯 MLTT 原语与 `axiom fn funext`，既有第一阶段程序的类型和定义等式保持成立。[同一类型](../semantics.md#s-id)
