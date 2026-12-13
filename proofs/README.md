# Spore 规范证明

在仓库根目录执行 `mise run test:proofs`。任务使用 [mise 指定的 Agda](../mise.toml) 和内置模块，启用 `--safe --without-K --no-libraries --warning=error`。`mise run test` 与 CI 都包含这一步。无需检出 Spore Lab。

## 从源码到证明

[检查入口](../syntax/proofs/check.mjs)用当前文法解析标准库和选定的静态案例。[转换器](../syntax/proofs/project.mjs)从解析树生成 Agda 声明，同时转换参数、结果类型和定义体。原语的源码签名须与模型中的操作匹配。每次检查都在新目录中进行。失败时可以在诊断指向的 `.artifacts/proofs-*/` 中查阅生成项。名字 `s-Int·add` 对应 `Int.add`，`s-id-to-path` 对应 `id_to_path`。

例如把 [负整数相加](../spec/stdlib/builtin.sp)中的 `Int.next(Int.nat_add(a, b))` 改成 `Int.nat_add(a, b)`，加法仍有正确的函数类型，但 [addition](IntegerLaws.agda) 在两个负数的分支失败。它将整数解释为正部减负部，移项后用自然数加法核对等式。

| 规范义务 | 实际检查 |
| --- | --- |
| [同一类型](../spec/semantics.md#s-id) | [基础案例](../spec/conformance/cases/static/accept/builtin-mltt.sp)检查开放动机和基例上的定义计算、运输、依赖对重建等。[相等定律](IdentityLaws.agda)还证明两次反向与恒等函数的合同性 |
| [路径](../spec/semantics.md#s-path) | 对 [cubical](../spec/stdlib/cubical.sp) 的定义体核验[两个逐点往返与函数外延性](../spec/conformance/cases/static/accept/identity-path-bridges.sp)，并检查[运输和归纳的反身见证](../spec/conformance/cases/static/accept/path-isset.sp) |
| [整数分类](../spec/semantics.md#s-integer-model) | [整数定律](IntegerLaws.agda)证明两种引入不相交、[重建](../spec/conformance/cases/static/accept/integer-computation.sp)、任意整数的加法和四种比较。检查三个后继引理与使用 [os.Byte](../spec/stdlib/os.sp) 的[显式自增证明](../spec/conformance/cases/static/accept/byte-successor-explicit.sp) |
| [宇宙](../spec/semantics.md#s-universe) | [分层类型码](Universes.agda)给出逐层解码、Π、Σ、W、同一类型与跨层消去的构造 |
| [结构维度](../spec/dimensions.md) | [面公式](CartesianFaces.agda)上证明投影与外部代入交换，并给出分别代入两端再取交的反例 |

反例直接来自[静态拒绝案例](../spec/conformance/cases/static/reject/)。只有 Agda 在对应定义体报告预期的项或类型不相等才通过。解析失败、未支持的语法、未解洞和缺少依赖都会使任务失败。

## 前提与边界

- [基础模型](Core.agda)用不同的阶段参数区分两个 `Id`。`builtin.funext` 仅作为显式参数提供给依赖它的证明。第二阶段的 `funext` 使用路径规则，不接收该参数。
- `Paths` 列出了常值路径、逐点应用与抽象、运输、归纳及计算见证。维度抽象只转换源码用到的三种形式。运输与归纳的反身计算需要路径见证。完整 Cartesian-Minimal 模型与 Kan 规则仍待构造。
- 转换器、[基础数据与消去器](Numbers.agda)及其与 Spore 的对应关系是受信任的部分。自然数、列表等使用模型的消去器。字节按依赖对解释，字面量的单位见证须通过范围检查。这里未验证通用证据搜索、求值顺序或运行时表示。
- 这些证明覆盖指定模型和源码片段。完整演算的一致性、编译器及独立内核的正确性仍属[证明目标](../spec/proof-goals.md)。证明任务不录入实现观察，也不改变规则状态。
