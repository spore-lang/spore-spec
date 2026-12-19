# Spore 的 Agda 模型与证明

从[核心一致性](Consistency.agda)、[结构化任务一致性](Task/Structured.agda)和[任务块展开一致性](Task/Desugar.agda)开始。三者给出相同方向的保证：在没有额外假设的空上下文中，合法的纯项、空请求签名上的 `Task` 或 `task { ... }` 块都不能构造出空类型的值。

```agda
consistency : Tm ε Empty → ⊥
consistent  : Task ∅ ⊥ → ⊥
consistent  : Block ∅ ⊥ → ⊥
```

后两行分别来自 `Task.Structured` 与 `Task.Desugar`。定理量化在各自语法中构造出的推导。若上下文本身假定空类型，就无法为它提供模型环境。带有静默发散或外部 I/O 的运行时计算（`~>`）被[纯度格与隔离模型](Purity/Lattice.agda)严格排除在纯核推导之外。

[观察与复核](Observations.md)给出 Rust 观察器与 Agda 回放的复现方法。[设计决策](DesignReview.md)记录平台、驱动、资源和数据通道的选择与验证边界。两份材料都不更改语言规则、符合性预期或已录入证据。

## 运行

在仓库根目录执行 `mise run test:proofs`。该任务固定 Agda 2.9.0，分两次检查，均使用内置模块，不读写接口缓存。也可直接运行以下命令。

```sh
agda --safe --without-K --no-libraries --warning=error --ignore-interfaces --no-write-interfaces -i proofs proofs/Everything.agda
agda --safe --cubical=no-glue --no-libraries --warning=error --ignore-interfaces --no-write-interfaces -i proofs proofs/Cubical/Everything.agda
```

[第一入口](Everything.agda)检查普通类型论中的核心推导和各专题证明。[第二入口](Cubical/Everything.agda)使用 Agda 的立方原语，给出路径规则与纯任务运输的具体模型。两者都不需要 Rust、Lab、外部 Agda 库或预置观察。执行 `mise run test` 另行检查本分支的规范、语法和工具。

## 从推导到值

[Syntax](Syntax.agda)以类型索引上下文、项、代入和计算等式。推导树放在 `--two-level` 的外层 `SSetω`，使语法本身无需沿区间运输。[Model](Model.agda)仍将对象语言的类型解释到通常的 `Set i`。语义值及其相等证明保留在这一层。外层没有给 Spore 增加一个可用来构造值的宇宙，纯核心演算也不包含内建代数作用、处理器或续延原语。

- `sound` 将开放项解释为环境到值的函数。`conversion` 解释可转换的类型，`computation` 解释计算等式。代入、弱化、依赖函数与依赖对、归纳、整数运算、条件精化 `When` 和同一类型消去都有对应分支。开放的动机和基例在反身证据上直接计算。
- [Task.Structured](Task/Structured.agda)将标准库 [`task.Cleanup`](../spec/stdlib/task.sp) 与 [`task.Task`](../spec/stdlib/task.sp) 建模为良基归纳依赖树（`Done`、`Suspend`、`Bracket`、`Race`、`All`）。`Task.bind` 仅延展外层 `next`，保证资源释放与败者清理严格先于外层后续计算。
- [Task.Cancellation](Task/Cancellation.agda)保留普通请求树无法区分普通请求与必须清理的不可能性定理 `Interface.insufficient`，并证明 `Driver.cancel` 返回 `CancelOutcome`（`Cancelled`／`AlreadyCompleted`）时获取与取消竞争不泄漏资源，资源获取与不可中断 `Cleanup` 满足精确一一对应（`zero-leaks`）。
- 路径部分显式参数化于 [PathRules](PathRules.agda)。[具体实例](Cubical/Applications.agda)把同一套核心解释用于真实区间、端点、路径和 `Id` 合成，排除零到一的闭路径、空类型到单位类型的闭同一证明以及空签名上的假路径任务。[Paths](Paths.agda)核验函数外延性展开及代入。

## 纯度、结构化任务与清理

纯核心与运行时分层对应 `main` 已合入的[纯度系统](../spec/semantics.md#s-purity)与[结构化任务](../spec/semantics.md#s-task)。

| 需要核验的性质 | 构造与结论 |
| --- | --- |
| 二值纯度格与隔离 | [Lattice](Purity/Lattice.agda)证明 `Pure ≤ Runtime` 构成有界并半格，`Pure` 函数协变嵌入 `Runtime`；`loop-not-pure` 证明 `fn loop() ~> Empty` 无纯终止证书，`Separation.runtime-distinct` 证明两个 `Unit ~> Unit` 函数可按观察区分，因而 `~>` 不能在纯核中擦除为 `->`。 |
| 符号纯度 | [Symbolic](Purity/Symbolic.agda)证明任意纯度赋值下的归一化，变量集合包含判定的可靠性、完备性与已知下界的最小并。 |
| 共享状态与擦除 | [Reference](Purity/Reference.agda)以带类型的存储证明分配保持已有地址、写后读、别名可见性、互异单元不干扰和擦除时保留实参求值。 |
| 发散与步进模拟 | [Partial](Purity/Partial.agda)将未证终止的运行时计算建模为带 `tick` 的步进机，给出无终止证书的自环 `again`，并证明锁步模拟同时保持和反射发散。 |
| 依赖请求树 | [Tree](Task/Tree.agda)定义按请求值依赖应答族的 `Tree`，证明单子律、良基性 `Finite`、`no-loop` 无穷链排除以及保存依赖索引的 `save`。 |
| 结构化任务与纯一致性 | [Structured](Task/Structured.agda)分别量化请求、应答和结果的宇宙层级，定义 `Cleanup` 与 `Task`（`Bracket`／`Race`／`All`），证明 `Task.bind` 保持作用域边界与单子律、`Task ∅ ⊥ → ⊥` 与纯顺序仿真 `sequential-bind`。 |
| 单请求续接 | [Structured](Task/Structured.agda)的 `request-then` 独立量化应答和结果层级，同层时与请求再绑定等价。[Cubical.Task](Cubical/Task.agda)核验路径运输。[ScopeReplay](Replay.agda)分别核对交付计划和执行计划的时点。 |
| 凭证与依赖应答 | [Ticket](Task/Ticket.agda)保留旧公开凭证的反例。[Submission](Task/Submission.agda)为普通请求、获取与清理建立实例、运行和序号索引的登记表。`same-request` 验证活跃凭证的依赖索引，`keeps-active` 保持已有提交，`once` 和 `drain-once` 分别排除再次认领和再次投递缓冲结果。 |
| 取消竞争与零泄漏 | [Cancellation](Task/Cancellation.agda)证明普通请求树无法区分普通请求与清理义务（`Interface.insufficient`）；在含 `CancelOutcome` 的执行机上证明资源获取与不可中断清理的双射 `zero-leaks`、计数守恒、嵌套 `Bracket` LIFO 清理以及 `Race` 败者清理先于 `next`。 |
| 状态机与无界循环 | [Machine](Task/Machine.agda)分离纯有界仿真 `simulate`（满足事件列表拼接律）与无界运行循环 `runtime-loop`／`autonomous`，证明长期循环无纯终止证书而须留在 `~>`。 |
| `task`／`await` 展开 | [Desugar](Task/Desugar.agda)建模 `task { ... }` 块到 `Task.bind`／`done` 的左到右 ANF 展开，证明尾 `await` 等价、顺序仿真一致与纯一致性。 |
| 清理与返回值 | [ScopeReplay](Replay.agda)在串行成功轨迹中核对操作顺序，并证明返回值与 `Task.Structured.sequential` 一致。返回已关闭的句柄或捕获它的闭包，均可与正确的清理次序共存。[对照程序](../tests/observers/decisions.sp) |
| 擦除下的清理保持 | [Cleanup](Erasure/Cleanup.agda)证明精简布局上的清理闭包不读取擦除绑定、不产生 `invalid`，且在任意 `Host` 下产生与完整布局相同的清理命令序列。 |
| 纯任务立方运输 | [Cubical.Task](Cubical/Task.agda)在 `--safe --cubical=no-glue` 下证明 `Cleanup` 与 `Task` 组合子沿路径运输的自然性、纯任务箭头上的 Kan 填充以及不同请求的非坍塌性。 |

## 平台装配与可暂停执行

下面的模型对应[平台规则与竞争案例](https://github.com/spore-lang/spore-spec/pull/60)和[Rust 原型](https://github.com/spore-lang/spore/pull/171)。本分支的证明只依赖 Agda 内置模块与本地证明文件。

| 要检查的性质 | 证明入口与前提 |
| --- | --- |
| 谁能提供操作 | [Platform.Contract](Platform/Contract.agda) 用解析后的来源、目标、私有模块与双向端口表表达 `Link`。表的顺序可以不同，名称必须唯一，签名须逐项对应。证明普通库不能从传递关系获得平台模块，专用包须获准且属于同一平台，宿主操作须为运行时调用。 |
| 连接与实例隔离 | [Platform.Instances](Platform/Instances.agda) 将纯 `Adapter` 的导出绑定到实例宿主。连接在空请求签名下求值。对独立状态，`isolated` 证明两路事件流的投影等价性。实例 A、B、A 各写一次的结果分别为 `13` 和 `2`。丢弃写入的同签名实现说明类型不足以保证宿主行为。 |
| 暂停与恢复 | [Task.Resumption](Task/Resumption.agda) 为带依赖应答的请求树分别定义阻塞求值与小步执行。对固定状态转移和初态，`sound` 证明每个完成执行的提交与应答轨迹、结果、终态均与阻塞求值相同。`complete` 为每次调用任选有限等待步数，构造相应执行。调用坐标区分实例与代次，等待时不能重复提交。`no-replay` 证明同一次执行中已经消费的唤醒经过任意有限步都不会再被接受。 |
| 两个实例同时等待 | [Concurrent](Platform/Instances.agda) 对同一镜像的两个导出调用按提交、暂停与唤醒交错。事件正确路由且宿主状态独立时，`independent` 证明每个完成执行都保留两份独立的轨迹、结果与终态。`interleave` 给出任意有限等待下的交替执行，`suspended-output` 把前两次调用接回三条消息的回放。 |
| 释放期间的其他应答 | [Task.Release](Task/Release.agda) 从有效的登记项取得带有认领证据的依赖应答，证明已校验的兄弟应答按到达顺序追加，当前清理的每一步取得自身应答才能继续。嵌套清理可拆为内层前缀与外层后缀，两者共享同一中间队列。 |
| 资源生命周期 | [Platform.Resources](Platform/Resources.agda)形式化每个资源槽的串行转换。核验与登记操作权同步完成。`waits-for-every-use` 要求销毁前归还所有在途操作权，`stale-after-close` 在任意有限复用后仍拒绝旧句柄，`no-second-dispose` 排除重复销毁。 |
| 跨服务组合 | [Platform.Services](Platform/Services.agda)给出共享协议、依赖分派和跨服务竞速。`Batch.in-order` 对任意长度的单请求列表证明乱序到达仍按原位置返回，允许相同请求有不同应答。`Batch.correct` 在应答与给定纯宿主一致时接回顺序模型。具体的资源与计时器案例核验两次失效、字节内容、实际操作顺序和结果。 |
| 字节缓冲 | [Platform.Bytes](Platform/Bytes.agda)证明任意精化字节列表与带长度的缓冲区双向往返，判定自然数序列能否编码，并拒绝含 256 的序列。 |
| 竞争胜负 | [Task.Race](Task/Race.agda) 对立即完成或各有一次在途操作的两路分支，允许依赖应答的多步清理。`winner` 证明决定胜者后，等待败者取消及双方清理期间到达的应答不会推翻结果。`ToolTimer` 计算取消成功、取消时已经获取、清理期间收到计时通知和清理后取消计时器四条轨迹。 |

## 进程、计算工作与连续来源

| 模型 | 已检查的结论 |
| --- | --- |
| [Task.Ownership](Task/Ownership.agda) | `responsible` 要求新所有者有同一工作对应的接收证据。`same-scope` 证明首版工作始终由原作用域负责。`barrier` 分解任何已交付的历史，给出唯一决定、确认静止、完成清理、最后交付的顺序。 |
| [Platform.Capture](Platform/Capture.agda) | 对任意精化字节列表证明保留限额、原序前缀和精确的溢出条件。`chunked` 证明分块、空块及越界后继续排出均与一次性观察一致。EOF 由宿主另行提供。 |
| [Platform.Process](Platform/Process.agda) | 启动证据同时绑定实例、最终命令和授权目标。拒绝时无法构造该证据。立即入口与驱动同一计划一致。报表示例用依赖应答区分进程与计算，复用 `Batch.correct` 检查工作线程返回次序。 |
| [Task.Stream](Task/Stream.agda) | 对同层状态、元素与累加值给出有限归纳的库实现。在固定全应答宿主下，`correct` 和 `ordered` 分别证明折叠正确与元素有序。`counted` 限制拉取次数，`stopped` 排除结束后的新任务。 |

[回放](Observations.md)核验两组授权结果、五组流观察和一个真实宿主的报表数值。历史模型把线程退出、子进程回收和清理结束作为宿主确认的事实。它不证明操作系统必然应答、工具自身被隔离或所有后代都会退出。

## 其他已形式化主题

其余专题与纯度及任务分层相互独立，可按主题分别查阅。

| 主题 | 模块与结论 |
| --- | --- |
| 归纳与终止 | [Induction](Data/Induction.agda)构造依赖归纳族和 W 类型的消去与计算律。[Positivity](Data/Positivity.agda)拒绝负出现并给出反例。[WellFounded](Data/WellFounded.agda)、[Measures](Data/Measures.agda)、[Mutual](Data/Mutual.agda)、[SizeChange](Data/SizeChange.agda)、[Dickson](Data/Dickson.agda)、[FinitePowers](Data/FinitePowers.agda)、[Matrix](Data/Matrix.agda)、[Decision](Data/Decision.agda)与[CheckClosure](Data/CheckClosure.agda)核验良基度量与尺寸变化终止检查。[Indices](Data/Indices.agda)与[Kernel](Data/Kernel.agda)处理依赖索引捕获与归纳核心。 |
| 元组与普通解构 | [Tuple](Evidence/Tuple.agda)证明分量复用与逐臂选择结果相同，直接匹配只读取连续前缀，整值绑定读取全部。确定性任务解释给出提交位置的模拟。[Coverage.Binding](Evidence/Coverage.agda)把解构全域性归结到单臂覆盖并保留遗漏输入。 |
| 精化与条件证据 | [Decision](Evidence/Decision.agda)、[Convoy](Evidence/Convoy.agda)与[Ordered](Evidence/Ordered.agda)验证双向 Convoy 展开、短路与有序剩余证据。[Coverage](Evidence/Coverage.agda)对[模式矩阵](Evidence/Matrix.agda)的片段给出覆盖或遗漏值。[Completion](Evidence/Completion.agda)在依赖字段序列上证明补全的类型和求值顺序，包含局部证据与默认项。 |
| 对象与视图 | [Structure](Views/Structure.agda)、[Specialization](Views/Specialization.agda)讨论字段保留、固定实现、菱形路径与不成立的默认律。[Polarity](Views/Polarity.agda)、[Variance](Views/Variance.agda)及[Recursive](Views/Recursive.agda)覆盖正负位置、依赖运输与归纳容器，函数相等显式使用路径规则。 |
| 结构实例 | [Families](Views/Families.agda)区分构造、应用和数据，给出整个 Option 族上的 Monad。[Endomorphisms](Views/Endomorphisms.agda)从范畴的自同态构造幺半群，并核验函子对复合的保持。 |
| 主类型与求值 | [Principal](Inference/Principal.agda)证明已展开片段上的主类型唯一性。[Substitution](Inference/Substitution.agda)处理替换与单步保型。[Evaluation](Inference/Evaluation.agda)用逻辑关系证明闭项存在唯一按值求值结果，闭包对任意相关实参返回相关结果。 |
| 省略与重载求解 | [Unique](Inference/Unique.agda)在给定候选空间区分无解、唯一与歧义。[Diagnostic](Inference/Diagnostic.agda)、[Interpretation](Inference/Interpretation.agda)、[Grouping](Inference/Grouping.agda)和[Overload](Inference/Overload.agda)分别核验警告、解释、分组与选择。 |
| 宇宙层级与无压缩 | [Formation](Levels/Formation.agda)与[Decision](Levels/Decision.agda)处理后继、有限最大值、非累积和可分辨的环境。[Instantiation](Levels/Instantiation.agda)求解具有偏移的单未知量约束。[NoResizing](Levels/NoResizing.agda)用对角论证排除将高层类型统一压缩进小宇宙载体的普遍装箱。 |
| 整数与除法 | [Integer](Arithmetic/Integer.agda)检查符号分类、加法、比较和后继引理。[Euclidean](Arithmetic/Euclidean.agda)对所有符号组合及非零除数证明商余存在、唯一和余数界限。[Kernel](Arithmetic/Kernel.agda)连接逻辑前提、紧凑求值与 `Task.Tree` 续延下的安全性。 |
| 标准库纯编码 | [Encoding](Platform/Encoding.agda)证明取商余、分段前缀与字节范围检查的性质。`fold-correct` 对齐库算法的模型与独立 UTF-8 规约。`scalar-contract` 显式要求标量原语忠实于输入文本。 |
| 公设依赖 | [Certificate](Kernel/Certificate.agda)独立检查一个显式证书语言。[Dependencies](Kernel/Dependencies.agda)跟踪实际引用，[Boundary](Kernel/Boundary.agda)拒绝错误证据、缺失成员、洞和依赖公设的安全前提。[Carrier](Kernel/Carrier.agda)按观察字段区分不相关的假设与参与运输的假设。 |
| 运行时需求与擦除 | [Demand](Erasure/Demand.agda)与[Saturation](Erasure/Saturation.agda)构造有限图及带前提规则的最小解。[Constraints](Erasure/Constraints.agda)从[闭包片段](Erasure/Closure.agda)提取读取条件，先检查承诺再按入口删减。[Layout](Erasure/Layout.agda)、[Calling](Erasure/Calling.agda)与[Partial](Erasure/Partial.agda)分别处理上下文压缩、两种调用约定和可能发散的机器。 |
| 维度与路径 | [Faces](Cartesian/Faces.agda)和[Cover](Cartesian/Cover.agda)处理面公式、蕴涵与反例。[Extension](Cartesian/Extension.agda)、[Substitution](Cartesian/Substitution.agda)与[Checking](Cartesian/Checking.agda)核验边界、投影、分组和部分应用。[Identity](Cubical/Identity.agda)、[Kan](Cubical/Kan.agda)、[Views](Cubical/Views.agda)与[Erasure](Cubical/Erasure.agda)给出路径桥、盒子边界、依赖字段对齐与运输的模型。 |

## 还不能从这些结论推出什么

- Rust 的解析、展开、搜索、解释及宿主调用没有整体翻译到 Agda。独立证书检查器只接受所列证书语言。通过回放是一组具体程序的证据。
- 闭包求值、擦除模拟、矩阵检查、覆盖与唯一求解各自量化其模型中的输入。尚未给出完整表层语言对这些片段的统一保型翻译、任意定义相等的判定完备性或一般递归程序的自动终止判定。
- 运行时函数和共享单元可以作为值保存，调用与读写不进入纯定义归约。运行时箭头上的一般函数外延性、η 归约和立方填充没有在这里建立。
- 立方模型使用 Agda 的区间和合成运算。它验证所列等式可同时成立。Spore 的 Cartesian 维度语法另有独立模型。各类型构造上尚未定稿的 `coe`、`hcom`、`fhcom` 计算规则及整个系统的 Canonicity 仍见[待定边界](../spec/open-questions.md#完整立方计算)。
- 清理零泄漏定理以平台宿主履行 `Driver.submit_cleanup` 与 `Driver.cancel` 契约、且清理请求自身能够获得应答为前提。它不覆盖进程被操作系统强制终止等外部故障。
- 平台模型从解析完成的身份与类型开始。它不验证 TOML 解析器、原生目标代码、Rust 解释器或任意宿主的真实行为。两份实例刻意共享外部设备时，独立状态假设不成立。
- 宿主唤醒和任务提交各自有身份与防重放定理。把错误内容放在当前有效的票上仍可能通过，数据真实性依赖驱动。竞争模型聚焦两个分支的上述形态。一般的嵌套 `Race`／`All` 调度与 Rust 实现之间尚无完整精化证明。
