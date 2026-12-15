# Spore 的 Agda 模型与证明

从[核心一致性](Consistency.agda)、[含作用的闭程序](Effects/Kernel.agda)和[含清理的闭程序](Effects/Language.agda)开始。三者都有相同的结论。在没有额外假设的空上下文中，合法的纯项或已解除全部义务的程序不能产生空类型的值。

```agda
consistency : Tm ε Empty → ⊥
consistent : Program ε ∅ Empty → ⊥
consistent : Scoped ε ∅ ∅ Empty → ⊥
```

后两行分别来自不同模块。最后一行同时要求普通请求和必须应答的请求均已处理。定理量化在各自语法中构造出的推导。若上下文本身假定空类型，就无法为它提供模型环境。只有空作用上界而没有终止证书的计算也不在这些定理的范围内。

[观察与复核](Observations.md)给出 Rust 原型、组合案例和 Agda 回放的复现方法。[设计分歧](DesignReview.md)列出反例及待决策点。两份材料都不更改语言规则、符合性预期或已录入证据。

## 运行

在仓库根目录执行 `mise run test:proofs`。该任务固定 Agda 2.9.0，分两次检查，均使用内置模块，不读写接口缓存。也可直接运行以下命令。

```sh
agda --safe --without-K --no-libraries --warning=error --ignore-interfaces --no-write-interfaces -i proofs proofs/Everything.agda
agda --safe --cubical=no-glue --no-libraries --warning=error --ignore-interfaces --no-write-interfaces -i proofs proofs/Cubical/Everything.agda
```

[第一入口](Everything.agda)检查普通类型论中的核心推导和各专题证明。[第二入口](Cubical/Everything.agda)使用 Agda 的立方原语，给出路径规则的具体模型。两者都不需要 Rust、Lab、外部 Agda 库或预置观察。执行 `mise run test` 另行检查本分支的规范、语法和工具。

## 从推导到值

[Syntax](Syntax.agda)以类型索引上下文、项、代入和计算等式。推导树放在 `--two-level` 的外层 `SSetω`，使语法本身无需沿区间运输。[Model](Model.agda)仍将对象语言的类型解释到通常的 `Set i`。语义值及其相等证明保留在这一层。外层没有给 Spore 增加一个可用来构造值的宇宙。

- `sound` 将开放项解释为环境到值的函数。`conversion` 解释可转换的类型，`computation` 解释计算等式。代入、弱化、依赖函数与依赖对、归纳、整数运算和同一类型消去都有对应分支。开放的动机和基例在反身证据上直接计算。
- `evaluate` 将带作用推导解释为[依赖请求树](Effects/Tree.agda)。每个请求的子树按该请求的应答类型索引。`save-index` 将第一次计算的结果连同以它为索引的第二次结果一起返回。[例子](Effects/Kernel.agda)还展示了空应答与高层结果。
- `Effects.Language.eval` 将含 `defer` 的推导解释为[带退出路径的块](Effects/Scoped.agda)。清理表达式在登记时的环境中解释。普通请求有应答和丢弃两个出口，清理产生的请求须得到相应类型的应答。两个出口都带有良基推导。
- 路径部分显式参数化于 [PathRules](PathRules.agda)。[具体实例](Cubical/Applications.agda)把同一套核心解释用于真实区间、端点、路径和 `Id` 合成，并排除零到一的闭路径和空类型到单位类型的闭同一证明。[Paths](Paths.agda)核验函数外延性展开及代入。

## 作用与退出

小签名、穿透与清理分别按 #53、#54、#55 核验。#55 继承 #54，两者与 #53 采用的签名层级方案不同。这里在签名形成处采用 #53，保留 #54 的来源和 #55 的清理条件。[观察基线](Observations.md)固定各自的提交。

| 需要核验的性质 | 构造与结论 |
| --- | --- |
| 签名层级 | [Small](Effects/Small.agda)允许高层形成索引，每次请求的逻辑输入和应答在小宇宙中，擦除不改变这一要求。对任意载体，`NoResizing` 用对角论证排除能往返编码所有高层值的统一封装。 |
| 上界与深处理器 | [Rows](Effects/Rows.agda)要求映射保留每个应答纤维，证明扩大上界与复合、顺序执行相容。[Handler](Effects/Handler.agda)让臂只作一次丢弃或恢复决定，恢复递归处理严格子树。[Partial](Effects/Partial.agda)另行表示静默发散，给出无终止证书的自环。 |
| 抽象来源 | [Dispatch](Effects/Dispatch.agda)保留已知来源，首次选择时显式优先，两个不同的匹配集合无法得到唯一解。[Activation](Effects/Activation.agda)让闭包仅记录来源，并在每次调用时供应环境。[Projection](Effects/Projection.agda)对字段、分支、列表、隐式选择和多层调用证明分阶段供应环境与逐层特化观察相同，任意新增局部处理器不影响全抽象来源的观察。 |
| 恢复与丢弃 | [Scoped](Effects/Scoped.agda)区分显式丢弃、持有后退出、恢复前的计算及恢复后的计算。[Simulation](Effects/Simulation.agda)在每个挂起点同时比较所有应答和丢弃路径，证明登记、处理及外层应答保持关系。`same-provider` 比较同一清理在正常运行和丢弃期间的应答。 |
| 登记与实际启动 | [Ownership](Effects/Ownership.agda)给出活动栈、挂起段和递归展开的步进规则。[Occurrences](Effects/Occurrences.agda)由任意一段执行构造位置双射，将初始待办及新登记与最后待办及已启动动作对应。即使两次登记的内容完全相同，也不能合并。 |
| 清理应答链 | [Cleanup](Effects/Cleanup.agda)区分可能被展开的尾恢复与仍存活的外层应答。[Protocol](Effects/Protocol.agda)把有限应答计划与实际安装的操作臂、登记时的目标及执行日志关联。未履行的义务没有封闭程序的证明。 |
| 擦除后清理 | [Erasure.Defer](Erasure/Defer.agda)把一次执行映射到完整与精简两套栈，保留每个动作的原始目的地和请求日志。对已证明相关的清理动作，两边的应答路径可互相重放，目标不能到达无效结果。 |

## 其余证明目标

下表对应[证明目标](../spec/proof-goals.md)中的专题。每个结论以链接中定理的输入为准。各专题有不同的语法和前提，不能将它们直接合并为关于任意源码的定理。

| 主题 | 已检查的对象与边界 |
| --- | --- |
| 归纳与索引 | [Induction](Data/Induction.agda)、[Kernel](Data/Kernel.agda)给出 `W`、列表和索引族的归纳实例。[Positivity](Data/Positivity.agda)与[Mutual](Data/Mutual.agda)检查给定描述语言中的严格正性和互递归出现。[Indices](Data/Indices.agda)通过依赖对打开及封装分支索引，区分可用与已丢弃的索引。 |
| 递归证书 | [CheckClosure](Data/CheckClosure.agda)核验有限矩阵表的复合与下降条件。[SizeChange](Data/SizeChange.agda)、[有限幂](Data/FinitePowers.agda)和[Dickson 引理](Data/Dickson.agda)将矩阵证书联系到良基性。[Measures](Data/Measures.agda)为自然数仿射度量构造比较证明或反例赋值。 |
| 证据与补全 | [Decision](Evidence/Decision.agda)、[Convoy](Evidence/Convoy.agda)与[Ordered](Evidence/Ordered.agda)处理稳定主语、依赖分支、短路与有序剩余证据。[Coverage](Evidence/Coverage.agda)对[模式矩阵](Evidence/Matrix.agda)的片段给出覆盖或遗漏值。[Completion](Evidence/Completion.agda)在依赖字段序列上证明补全的类型和求值顺序，包含局部证据与默认项。 |
| 对象与视图 | [Structure](Views/Structure.agda)、[Specialization](Views/Specialization.agda)讨论字段保留、固定实现、菱形路径与不成立的默认律。[Polarity](Views/Polarity.agda)、[Variance](Views/Variance.agda)及[Recursive](Views/Recursive.agda)覆盖正负位置、依赖运输与归纳容器，函数相等显式使用路径规则。 |
| 结构实例 | [Families](Views/Families.agda)区分构造、应用和数据，给出整个 Option 族上的 Monad。[Endomorphisms](Views/Endomorphisms.agda)从范畴的自同态构造幺半群，并核验函子对复合的保持。 |
| 主类型与求值 | [Principal](Inference/Principal.agda)证明已展开片段上的主类型唯一性。[Substitution](Inference/Substitution.agda)处理替换与单步保型。[Evaluation](Inference/Evaluation.agda)用逻辑关系证明闭项存在唯一按值求值结果，闭包对任意相关实参返回相关结果。 |
| 省略、重载与作用求解 | [Unique](Inference/Unique.agda)在给定候选空间区分无解、唯一与歧义。[Diagnostic](Inference/Diagnostic.agda)、[Interpretation](Inference/Interpretation.agda)、[Grouping](Inference/Grouping.agda)和[Overload](Inference/Overload.agda)分别核验警告、解释、分组与选择。[Rows](Inference/Rows.agda)和[Instances](Inference/Instances.agda)区分最小集合解与无最小解的实例。 |
| 宇宙层级 | [Formation](Levels/Formation.agda)与[Decision](Levels/Decision.agda)处理后继、有限最大值、非累积和可分辨的环境。[Instantiation](Levels/Instantiation.agda)求解具有偏移的单未知量约束，显示逐点存在解不足以保证符号解存在。 |
| 整数与除法 | [Integer](Arithmetic/Integer.agda)检查符号分类、加法、比较和后继引理。[Euclidean](Arithmetic/Euclidean.agda)对所有符号组合及非零除数证明商余存在、唯一和余数界限。[Kernel](Arithmetic/Kernel.agda)连接逻辑前提、紧凑求值与应答后的安全性。 |
| 公设依赖 | [Certificate](Kernel/Certificate.agda)独立检查一个显式证书语言。[Dependencies](Kernel/Dependencies.agda)跟踪实际引用，[Boundary](Kernel/Boundary.agda)拒绝错误证据、缺失成员、洞和依赖公设的安全前提。[Carrier](Kernel/Carrier.agda)按观察字段区分不相关的假设与参与运输的假设。 |
| 运行时需求 | [Demand](Erasure/Demand.agda)与[Saturation](Erasure/Saturation.agda)构造有限图及带前提规则的最小解。[Constraints](Erasure/Constraints.agda)从[闭包片段](Erasure/Closure.agda)提取读取条件，先检查承诺再按入口删减。[Layout](Erasure/Layout.agda)、[Calling](Erasure/Calling.agda)与[Partial](Erasure/Partial.agda)分别处理上下文压缩、两种调用约定和可能发散的机器。 |
| 维度与路径 | [Faces](Cartesian/Faces.agda)和[Cover](Cartesian/Cover.agda)处理面公式、蕴涵与反例。[Extension](Cartesian/Extension.agda)、[Substitution](Cartesian/Substitution.agda)与[Checking](Cartesian/Checking.agda)核验边界、投影、分组和部分应用。[Identity](Cubical/Identity.agda)、[Kan](Cubical/Kan.agda)、[Views](Cubical/Views.agda)与[Erasure](Cubical/Erasure.agda)给出路径桥、盒子边界、依赖字段对齐与运输的模型。 |

## 还不能从这些结论推出什么

- Rust 的解析、展开、搜索、解释及宿主调用没有整体翻译到 Agda。独立证书检查器只接受所列证书语言。通过回放是一组具体程序的证据。
- 闭包求值、擦除模拟、矩阵检查、覆盖与唯一求解各自量化其模型中的输入。尚未给出完整表层语言对这些片段的统一保型翻译、任意定义相等的判定完备性或一般递归程序的自动终止判定。
- [作用的路径运输](Cubical/Effects.agda)需要在整个索引族上给出一致的路由、处理臂和清理应答。此前提下，先运输再处理和先处理再运输之间存在路径。相同标签的两个请求若目的地可区分，就没有这样的请求树同一路径。这个结果没有规定编译器如何自动取得整族证据。
- 立方模型使用 Agda 的区间和合成运算。它验证所列等式可同时成立。Spore 的 Cartesian 维度语法另有独立模型。各类型构造上尚未定稿的 `coe`、`hcom`、`fhcom` 计算规则及整个系统的 Canonicity 仍见[待定边界](../spec/open-questions.md#完整立方计算)。
- 清理保证以动作和应答链能够完成、宿主履约且区段确实退出为前提。它无法保证动作释放了用户打算释放的资源，也不覆盖进程被强制终止。
