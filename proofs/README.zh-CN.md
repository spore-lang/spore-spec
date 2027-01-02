# Spore 的 Agda 模型与证明

[English](README.md) · **简体中文**

这里用 Agda 研究 Spore 的元理论和运行时语义。例如，[纯核心一致性定理](Consistency.agda)证明，在模型的空上下文中无法构造空类型的项。用户写在 `.sp` 文件里的证明由 Spore 编译器直接检查，不会翻译成 Agda。

模型还覆盖纯度隔离、结构化任务与取消清理、平台资源与进程，以及路径和 [Glue](../spec/glue.md)。具体定理与前提见各 `.agda` 模块文件头。

## 运行

本目录的模型与证明使用 Agda 2.9.0 检查。

```sh
mise run test:proofs
```

[任务定义](../mise.toml)列出每个入口实际使用的检查选项。所有入口都使用 `--safe`，将警告视为错误，并忽略已有接口。

## 入口与结构

五个入口各自从源码检查。普通入口和四个立方入口并行使用两份独立的 `proofs/` 副本。两个进程分别写入自己的目录，共享模块也按各自的选项重查。任务先清除副本中已有的接口，结束时要求每个 `.agda` 文件至少在一份副本中生成接口，随后删除临时目录。每个进程使用 `-M5G -A16m`，同时最多两个进程。合计 10 GiB 的堆上限不含进程的其他内存。

[Agda 2.9.0 的 `--ignore-interfaces` 选项](https://agda.readthedocs.io/en/v2.9.0/tools/command-line-options.html)仍会读取内置模块的接口。任务为每个入口单独设置 `Agda_datadir` 并用 `--setup` 初始化原语库。这样首次运行时两个进程可以各自创建原语文件，`--cubical=no-glue` 下生成的 `Agda.Builtin.Equality` 接口也不会被后续的 `--cubical=compatible` 入口复用。

- [Everything.agda](Everything.agda) — 普通类型论入口，汇总核心一致性（[Consistency.agda](Consistency.agda)）、算术、擦除、推断、宇宙层级、平台契约（`Platform/`）、纯度（`Purity/`）、任务与清理（`Task/`）、视图（`Views/`）及观察回放谓词（[Replay.agda](Replay.agda)）。
  - [Cartesian/Products.agda](Cartesian/Products.agda) 在同一进程中检查依赖运行时箭头的函数表示、填充和相干性实例。
- [Cubical/Everything.agda](Cubical/Everything.agda) 在 `--cubical=no-glue` 下验证路径、Kan 运输、身份桥接与纯任务运输。
- [Cubical/Reference.agda](Cubical/Reference.agda) 用 `--cubical=compatible` 检查共享堆模型，再用模块自身的 `--cubical` 检查引用填充和取反运输。
- [Cubical/Glue.agda](Cubical/Glue.agda) 单独启用 `--cubical`，复用前一入口的相等桥接。由模块自身指定该选项，避免给共享依赖全局开启 Glue。
- [Cubical/Diagrams.agda](Cubical/Diagrams.agda) 检查[同一层级中的依赖箭头](Cartesian/README.md)、开放项的填充、机器、单价性和两次运行的隔离定理，以及不相干盒子的反例。观察者的推导使用 `--two-level`，语义仍在普通的 Agda 宇宙中。这个入口同时检查以下两组实例，共享依赖使用 `--cubical=compatible`。
  - [Cubical/Guarded.agda](Cubical/Guarded.agda) 将 Cartesian 定理实例化到含非平凡自环的高阶结果，并检查高阶立方体的计算比较和统一编码的反例。
  - [Cubical/Probes.agda](Cubical/Probes.agda) 检查参数限制不可逆、局部新增实参、高阶返回值等实例。

> [Replay.agda](Replay.agda) 保留给外部编译器回放验证器（`open import Replay`）复用，不依赖任何特定实现仓库。

## 引用、别名和运输

[Purity.Reference](Purity/Reference.agda) 的世界 Γ 是当前堆的类型列表。`Slot Γ` 只标识已分配的位置，`Cell(s)` 由该位置的存储类型确定。给客户端的引用在同一宇宙层内带一个纯等价，采用 [S-glue](../spec/glue.md#s-glue) 的可缩纤维定义。

```text
Handle Γ A = (s : Slot Γ, e : Equiv[Cell(s), A])
read  (s, e)   h = forward(e, get(s, h))
write (s, e) x h = set(s, backward(e, x), h)
```

- [ReferencePath](Purity/ReferencePath.agda) 从抽象路径规则推出沿任意类型路径运输保持位置。原引用写入的值经新引用读取时正向转换，新引用写入的值经原引用读取时反向转换。经过 `Path.to_id` 的运输与直接运输之间有路径。运输本身无需堆参数。
- `Store.Views.expose` 将已有的类型化地址嵌入新表示，保持原来的读写。新分配一格时，旧引用仍指向原来的内容，写入不会改变新格。提升旧引用与类型运输交换。空堆没有可用引用。位置构成集合，无需假设类型代码或存储值构成集合。
- [Cartesian.Cells](Cartesian/Cells.agda) 在单个 Cartesian 图中，利用新鲜坐标处的侧面位置及其特化等式，将引用填充归约到初值所在位置的等价族填充。它证明起点、侧面、对角退化和位置不变。`Switching.impossible` 展示逐点 `Box` 可以在两个同类型地址间跳变，因而仍需要侧面的代入数据。
- [Cubical.Reference](Cubical/Reference.agda) 在 Agda 的 De Morgan 模型中对固定世界给出依赖填充，并沿填充验证地址及读写。堆里一格存布尔值，一格存状态转换函数。闭例用 `refl` 验证取反自环下的双向别名行为。运输函数的返回类型后，执行结果改变，写回的堆相同。

这组结果不假定源码已开放 `Ref` 的 Kan 规则。一般 Cartesian 等价族的填充及其代入律、存储可捕获未来堆的递归闭包、编译器对转换的保留仍须分别验证。

## 验证边界

- [Arithmetic.DirectedRounding](Arithmetic/DirectedRounding.agda) 验证 [D-float](../spec/semantics.md#d-float) 的定向转换。在排除 NaN 的数值序上，若最近舍入保序且精确保持可表示值，相邻操作返回直接前驱，则按回转比较修正至多一步得到最紧下界。反转次序并用后继得到最紧上界。模型允许无穷与数值相等的两个零，不证明具体位编码、零的符号或硬件满足这些前提。
- [Arithmetic.MachineInt](Arithmetic/MachineInt.agda) 验证 [D-machine-int](../spec/semantics.md#d-machine-int) 的区间模型。对任意合法有界区间，证明饱和钳位 `clamp` 保界、在界内幂等且单调，模 `suc m` 回绕 `wrap` 落入区间并在界内保持不变，`try-from` 精确刻画区间成员，有符号极小值取反与除以 `-1` 的饱和／回绕／受检／余数角例均保持区间封闭且无运行时失败。不涉及按位运算、移位、字节序编码与硬件指令翻译。
- [Arithmetic.Rational](Arithmetic/Rational.agda) 验证 [D-rational](../spec/semantics.md#d-rational) 的精确有理算术模型。在正分母整数比及交叉相乘等价下证明等价关系与运算合同性、加法逆元和任意非零除数除法的右逆定律。模型使用未约分比值作为代数商模型，不证明规范最大公约数约分算法与十进制字面量解析。
- [Cubical.Identity](Cubical/Identity.agda) 验证 `Path.funext` 与 `Path.pointwise` 的两个复合都按定义等于输入。该模型把路径归纳定义为运输，因而可从常值族的运输计算律推出归纳的反身计算律；这不为源码中的 `Path.induct` 增加定义归约。
- [Data.Array](Data/Array.agda) 验证 `Array.from_list` 的列表遍历模型：下标等于前缀长度时取出紧随其后的元素；负下标和从列表长度起的所有下标都返回备用值。不涉及实参求值次序或原生存储布局。
- [PathRules.Derived](PathRules.agda) 在给定路径规则的前提下，从可缩性推出任意两点间存在路径，并用两次桥接的往返路径在 `is_set(A)` 和 `Id.is_set(A)` 之间显式转换。这里没有断言任意 A 都满足唯一性，也不把两种证据视为定义相等。
- 证明覆盖模型层推导，不等同于对任意编译器前端、解释器或原生目标代码的整体翻译验证。
- [Inference.Unfolding](Inference/Unfolding.agda) 用定义方程生成转换关系。[按需判定](Inference/HeadComparison.agda) 从两侧的求值推导计算充分上界，遇到不一致的子项还可以提前给出反证。[源程序回放](Cartesian/README.md#定义展开与结构递降) 将形参投影、空列表和按尾部递归重建列表接入同一求值器，并分别检查它们与内核的对应。任意 Rust 执行的保义仍在证明范围之外。
- [Inference.Opacity](Inference/Opacity.agda) 在 `Inference.Principal` 片段中固定已解析的槽位、所属模块、`open` 标记和类型上下文。`within` 允许本模块展开，`one-hop` 证明展开别名不会解锁外部未开放的目标，`local-preservation` 证明受限归约保型。`replace-imports` 在保留本模块和开放方程的条件下重放客户端的有限归约序列（含绑定器下的步骤）。它不证明外部实现满足导出性质，也不要求替换前后的运行结果相同。
- 清理零泄漏、进程回收与实例隔离依赖宿主履约前提；不覆盖操作系统强制终止或跨共享设备干扰。
- [Task.Pending](Task/Pending.agda) 将清理期间的应答队列与同一次运行的凭证表关联。给定有效初始队列、完成的清理轨迹和逐项核验的应答，`after-cleanup` 证明所有暂存项仍持有原应答、凭证互异。`extract` 证明取消时可单独取走任一项而不改变其余项的次序；`clear` 给出清空有限队列的合法步骤，已取走的凭证不能重新使用。它不证明宿主最终应答或任意嵌套任务与执行器的对应。
- [Task.CleanupDriver](Task/CleanupDriver.agda) 对一次不可中断清理建模。`sound` 从同一次执行导出清理轨迹与凭证核验记录。即使[兄弟分支提交相同请求](../spec/conformance/cases/dynamic/ok/task-cleanup-ticket.sp)，暂存它的应答也不会占用清理的凭证。`completed` 证明有效队列按到达顺序扩展，`retired` 证明本次提交的清理凭证结束后都已失效。驱动按原凭证提供相同顺序的类型正确应答时，`reschedule` 和 `same-trace` 允许在每次应答前插入有限次暂停，保持可见事件、最终凭证表和队列。不证明整个调度器的正确性或宿主进展。
- [Erasure.Guarded](Erasure/Guarded.agda) 研究有兜底臂的有序匹配。主语只求值一次。守卫失败时，下一臂复用主语，不继承本臂的绑定，也不撤销已经发生的操作。`preserves` 证明，擦除成功证据的存储位置、把逐臂试探改为直接跳转，保留了请求顺序和返回值。对同一应答函数和初始状态，`Runs.same-outcome` 证明两边完成的执行即使暂停次数不同，请求、应答、结果和最终状态也相同。不涉及证据推断、主语构造或无限执行。
- [Evidence.Tuple](Evidence/Tuple.agda) 的 `strict` 在顺序任务解释下证明主语构造按序记录每个位置，再进入任意续体。`shared` 证明合并各臂不改变完整记录和首个成功结果。位置记录不是任意并发宿主的提交日志。
- [Cartesian.Substitution.Applied](Cartesian/Substitution.agda) 证明：若完整纤维上的判断在代入和逐点相等的重命名下稳定，则按实际坐标拉回面、检查每个可达交集的通用点，等价于检查所有满足原面条件的代入。它不证明某个编译器的 Kan 判定满足这些前提。
- [Cartesian.Filling](Cartesian/Filling.agda) 在单个维度环境中，从给定的 `coe` 和各纤维的 `hcom` 推导依赖合成与填充，验证取值、代入后同端点退化和侧面计算。不假设任意类型都配备这些操作，也未证明操作在不同环境之间的自然性。
- [Cartesian.Faces](Cartesian/Faces.agda) 在内核面条件上验证代入的复合，并证明新鲜坐标上成立的条件可以特化到任意坐标。两端都成立的条件仍可能不满足这一前提。
- [Cartesian.Glue](Cartesian/Glue.agda) 沿用单个维度环境。`Align` 在给定候选合成与相容的局部合成时，通过增加一个侧面保留局部计算。`Derive` 以类型编码、等价、恒等等价、Glue 形成及面限制为参数，推出类型路径端点。在给定侧面反向转换等价、同端点律与侧面相容性时，还推出宇宙填充的侧面和对角计算。这里用 Agda 的等式表达这些条件，不证明 Spore 转换检查器的归约。
- [Cubical.Glue](Cubical/Glue.agda) 用 Agda 内建 Glue 在 De Morgan 模型中验证一般的运输计算路径、等价与类型路径的双向往返，以及经 `Path.to_id` 运输的一致性。布尔取反的两个闭例用 `refl` 检查实际归约。`distinct-loops` 由此排除从恒等自环到取反自环的路径。该模型用到区间反转和交、并，不能据此为 Cartesian 维度添加这些操作。
- 完整 Cartesian Glue 的 Kan 结构、各类构造的代入自然性和全局规范性仍需证明。运行时箭头的填充条件见下文。模型没有给运行时函数增加外延性。

## 受保护计算的 Cartesian 填充

固定小协议 `S`，要求命令类型满足 `IsSet`，允许回复类型依赖命令。在观察深度零只能看到截断点。深度增加一步后可以返回当前层的值、静默推进一步，或发出命令并为每种回复保留一个延续。后两种情况只使用前一层。记第 n 层结果族为 A(n)，计算的观察族为 T。

```text
T(0)     = Cut
T(n + 1) ≅ Step S A(n) T(n)
```

[GuardedExamples.Presentation](Cartesian/GuardedExamples.agda) 的 `pack` 和 `unpack` 与 [Purity.Partial.Step](Purity/Partial.agda) 双向往返。各层保持结果族的宇宙层级。证明以 [PathRules.Rules](PathRules.agda) 为参数，用其导出的纯函数外延性处理所有回复分支。没有假设 T 自带填充。

1. [Uniform](Cartesian/Uniform.agda) 的 `Tube` 为每个维度代入保留一个相容的 `Box`。目标坐标可以是自由变量。`Filler` 验证起点、侧面、代入后对角退化和继续代入的自然性。空侧面给出 `coe`，固定载体的填充在目标处给出 `hcom`。
2. [Container](Cartesian/Container.agda) 的 `Split.at-wall` 把新鲜维度分别代成起点与任意坐标，证明活跃侧面的节点种类和命令与初值一致。因此可以逐个位置填充，无需比较回复或返回值是否相等。
3. [Guarded](Cartesian/Guarded.agda) 的 `stage-kan` 从各 A(n) 的填充构造各 T(n) 的填充。`stage-laws` 保持恒等与复合。若结果族的填充与重新代入相容，`Dimensions.substitute` 证明先代入再独立填充与先填充再代入一致，包括代入后才激活的侧面。
4. 若结果的截短与维度代入、填充相容，`Time.square` 与 `Time.coherent` 把这两条性质提升到计算。`Time.Limit.solution` 同时给出所有深度的答案及相邻层的截短等式。以上结论不要求返回值或回复是集合。

把所有层作为一个 Agda 记录 `Cone` 使用会产生额外义务。运输观察序列后，它携带的截短等式还须与目标记录的截短等式相等。[GuardedLimit](Cartesian/GuardedLimit.agda) 的 `Equality.required` 和 `enough` 刻画了这项义务。

[Coherence](Cartesian/Coherence.agda) 的 `Lifts f` 要求任意以 f(x) 为基点的自环都能从 x 处的自环映出。`Tower.Align` 自底向上调整观察之间的路径，使相邻层的方形交换。端点保持原样，路径本身可能改变。对函数分支，`Paths.realize` 通过逐点路径的图构造函数相等，并证明求值能恢复每条指定的路径。

- `Higher.kan` 对整个记录证明起点、侧面和自然性，前提是结果截短映射能提升自环。`Higher.laws` 保持恒等和复合，`Restrict.substitute` 比较重新代入和独立填充的整条记录。
- 若结果类型不随观察深度变化，截短为恒等映射，`Constant.Fill` 允许任意高阶结果。结果仍可随维度变化。若每层结果纤维都是集合，`Sets` 允许任意满足上述代入和填充条件的截短映射。
- [Cubical.Guarded](Cubical/Guarded.agda) 检查返回小类型的计算记录可填充，且返回 Bool 的恒等与取反两条自环仍可区分。`not-automatic` 证明从单点映到 Bool 这个类型的常函数不能提升取反自环。这限定了该充分条件的适用范围。

[GuardedExamples](Cartesian/GuardedExamples.agda) 还检查了请求和静默步之后的布尔取反运输、维度合并时无限静默计算的侧面，以及布尔结果下的记录相等。下文在受限的闭包机上进一步验证递归存储。全部运行时递归的翻译和源码的定义相等仍待验证。`S-purity` 与 `S-path` 的限制保持不变。

## 堆中闭包的递归调用

一个闭包能否先写入一格存储，再通过自己捕获的地址调用自己？[Store](Cartesian/Store.agda) 将闭包表示为代码标签、捕获的地址和捕获的值。堆的长度决定哪些地址有效。先分配一格，再把捕获该格地址的闭包写进去，就能从空堆建立循环。每次调用都重新读取当前堆中的闭包，形成一个受保护的静默步。

[StoreExamples](Cartesian/StoreExamples.agda) 中的两个程序从空堆开始，前三步相同。先分配 r，把捕获 r 的闭包写进 r，再通过 r 调用它。

| 程序 | 运行方式 | 机器检查的结果 |
|---|---|---|
| `returns` | 再分配一格，重入旧闭包，覆盖 r 后再次调用 r | 七次转移后返回，比较最终的活动闭包以及两格存储的全部捕获值 |
| `Growing` | 每轮分配一格，继续通过旧地址调用自己 | 对任意 n，经过 3 + 2n 次转移时有 n + 1 格。任意深度只能观察到静默步，无法构造终止证书 |

新格中的闭包把两个捕获值对调，因而错误地跟随新地址会改变结果。`Mutual` 还检查了两格相互调用，以及通过地址复制一个已有闭包时，复制品仍指向原来的目标。`Move` 对两种运行的完整计算做 Cartesian `coe`，检查捕获值取反后的结果和发散行为。`Diagonal` 检查合并维度后才激活的侧面。

### 填充与执行如何相容

1. [Execution](Cartesian/Execution.agda) 把堆大小、控制状态和全部地址当作离散形状。每一步可以改变形状，并指明新状态中的每个值来自旧状态的哪个位置。各位置的值可有高阶路径。`Fill.commute` 证明先填充输入再执行，与执行边界再填充输出得到相等的完整计算记录。`Reindex.Again.after` 覆盖独立重新代入。
2. [StoreExecution](Cartesian/StoreExecution.agda) 用 [Purity.Partial](Purity/Partial.agda) 的机器直接解释闭包指令。`step-law` 比较单步，`AtPoint.agrees` 对任意深度比较直接解释与上述位置映射的结果。[StoreHeap](Cartesian/StoreHeap.agda) 把各个堆大小下的读写解释到 [Purity.Reference](Purity/Reference.agda) 的同类型存储格，并核对分配后旧地址和捕获地址的变化。
3. [StoreExtension](Cartesian/StoreExtension.agda) 允许把原地址单射到更大的堆，同时逐个转换捕获值。其余位置可放任意闭包。两个程序分配时一起扩展单射，写入时保留别名。`Future.compatible` 比较全部观察，`divergence` 给出发散的双向蕴含。`Filling.AtTarget.Larger.compare` 将填充后的运行与扩展堆上的直接解释联系起来。

### 模型边界

代码标签组成集合，指令按标签和布尔参数选择。调用采用尾调用，堆里存放同一套指令所描述的闭包。每个闭包可捕获多个地址和值。指令可以复制、丢弃或重新排列捕获值，不能检查任意高阶值来决定控制流。位置上的结果族须有相容的 Kan 填充，完整记录的返回类型在观察深度上保持固定。实际堆大小可以无界增长，因为它是机器状态的一部分。

闭包机的证明不要求任意相等证据唯一。任意依赖闭包的机器实现、不同调用签名的混合堆、沿任意单价路径运输递归存储以及从 Spore 源码到这台机器的保义翻译均未覆盖。

## 依赖运行时箭头的 Cartesian 填充

**单一 `Type` 的构造与边界**见[证明导读](Cartesian/README.md)。在同一个模型中，参数限制可以合并或增加实参，返回族可以同时依赖实参和填充坐标。开放项的盒子可以直接填充。若改用只给出逐次比较的外部 `Uniform.Tube`，还要核对比较路径能否同时成立。两种输入在高阶元理论下有可验证的差异。

[纯度隔离的语法证明](Cartesian/README.md#从类型推导得到隔离)涵盖一个带纯度、依赖调用和宇宙运输的片段。即使在观察前做多次 `hcom`，纯程序也不能通过比较最终布尔结果来区分两个运行时闭包。[局部侧面和维度应用](Cartesian/README.md#从侧面语法到内核计算)给出了已证明的定义归约、与内核的逐项对应和适用范围。

在上述固定协议下，把 `A ~> B(x)` 的应用解释为把纯参数 x 映到受保护计算 `T_S(B(x))`。结果类型可依赖维度和 x，在不同观察深度保持一致。填充只构造计算记录，不执行请求，也不要求计算终止。

给定起点 r 处的函数 f 和侧面 φ 上的函数 g，要在目标 s 处应用到 `x : A(s)`。先从 s 反向填充参数，再沿这条参数线正向填充计算。最后一步沿起点律给出的相等证据 p 校正结果类型。

```text
a(t) = fill_A(s, x, ∅) @t
p    : a(s) ≡ x
d    = fill_(t ↦ T_S(B(t, a(t))))(r, f(a(r)), φ ↦ (t ↦ g(t)(a(t))))
result(s, x) = transport_(z ↦ T_S(B(s, z))) p (d @s)
```

空侧面给出 `coe`，固定载体时在目标处取值得到 `hcom`。s 可为自由维度。证明没有使用区间反转、交或并。

### 从开放参数到函数对象

- 参数域固定时，[RuntimeArrow.Fixed.Build](Cartesian/RuntimeArrow.agda) 直接给出整个箭头的 `Kan arrow`。对每个 x，纯结果线 B(x) 须有保持相同边界数据的填充。若它们满足恒等、复合和独立代入律，箭头也满足这些律。参数与结果都可以有高阶路径。
- 参数域也随维度变化时，限制一个函数所需的局部参数未必来自原环境。[Dependent.Local.input](Cartesian/Dependent.agda) 在该参数自己的维度环境中构造开放参数。`Boundary` 要求函数边界在所有进一步代入下相容。`Fill` 对任意开放参数证明起点、侧面和代入后才发生的对角退化。下文在这个应用公式上构造整个函数对象。

开放参数版本给出以下引理。

1. [Argument.Domain](Cartesian/Argument.agda) 要求 A 的限制满足恒等和复合，局部填充与代入相容。比较两次反向填充时，回到 x 的两条路径可能不同。`Point.extend-loop` 把差异形成的自环延伸到整条参数线。`Correct` 只调整自然性证据，使校正结果类型所需的三角形交换。`Application.natural-result` 因此不需要假设 A 是集合。
2. 对每条参数线 a，需要纯结果线 B[a] 的填充保持相同边界数据。[Dependent.Reindex.Stability.Direct](Cartesian/Dependent.agda) 要求在参数值逐字相同的拉回上，独立填充与原填充一致，允许两边证明参数自然性的证据不同。`Graph.collapse` 把这条律推广到参数值之间给定了逐点路径的情形。
3. [RuntimeArrow](Cartesian/RuntimeArrow.agda) 的 `Along.Stable.kan` 和 `Structure.laws` 分别把填充和限制律提升到完整计算记录，包括截短等式。`Substitute.Uniform.substitute` 用上述纯代入律证明重新填充与限制结果相等，覆盖合并维度后才生效的侧面。`Again.reapply` 还允许独立给出与代入相符的参数。只验证单个盒子时，`Again.commute` 只需要该次校正对应的相容性。

### 变化参数域的完整填充

[Exponential.Guard.Lift.Pi.kan](Cartesian/Exponential.agda) 的结论是 `Kan (Product.obj P)`。输入是任意合法的函数盒，输出是整条函数线，满足起点、侧面和进一步限制下的自然性。由 `Filler.after-diagonal` 还得到代入后起点与目标重合时的退化律。证明依赖以下条件。

- 参数域 A 有恒等和复合律，并能对任意局部实参做一致的反向 `coe`。[Context.FromCoe.aligned](Cartesian/Context.agda) 从回到原参数的等式和逐次代入的自然性导出 `Transport.triangle`。它只调整比较路径，保留参数值和回到原参数的那条路径。
- 纯结果族 B 沿所选参数线，在带有目标维度和实参的上下文中有一致填充。具体接口为 `Over.Filling` 和 `Compare.Preserved`，要求缩小到对后续代入封闭的子上下文时，匹配边界给出相等答案。仅为每个闭实参提供一个独立的 `Kan` 不够。
- [Kripke.Product](Cartesian/Kripke.agda) 表示到受保护计算的依赖函数。它要求限制律、应用与限制交换、抽象及其 β 律，以及在所有后续环境中应用相等足以判定对象相等。这个接口不含填充操作。外延性只用于模型中代表元的相等。

构造时，[Branch.Layer](Cartesian/Branch.agda) 按计算开头的返回、静默或请求划分子上下文。同一函数可以对不同输入选不同分支。引入新维度再代回，证明侧面和起点选择同一分支。`Guard.Lift.coherent` 证明先填再截短与先截短再填相等，`full` 因而可以组装完整计算记录。[Context.Over.Solve](Cartesian/Context.agda) 用三角形等式证明结果类型的校正与代入交换。[Kripke.Assemble](Cartesian/Kripke.agda) 最后把开放应用的等式提升成函数等式。

### 独立代入

任取维度代入 δ，拉回选定的参数运输，并为拉回后的纯结果族独立提供填充。若两边纯填充满足 `Compare.Preserved`，且函数表示的换基映射与限制和应用交换，则 [Substitution.Stable.Represented.uniform](Cartesian/Exponential.agda) 比较任意两份匹配的函数边界。`substitute` 还通过 [Uniform.ChangeTube](Cartesian/Uniform.agda) 实际构造新的函数盒，证明下式。

```text
change_δ (fill_old(box) @t) ≡ fill_new(pull_δ(box)) @t
```

右边重新运行填充，包含代入后才成立的侧面。等式比较两个函数，包括新环境下才有的参数。它允许两边给出不同的边界相容性证明。这里要求参数运输随 δ 拉回，未比较任意两套彼此无关的运输选择。

### 哪些函数可以按应用结果判等

| 构造 | 额外条件 | 已验证的结论 |
| --- | --- | --- |
| [Kripke.Maps](Cartesian/Kripke.agda) | 每个立方体上，纯返回值在 Agda 中的相等证据唯一 | `Guard.Cubes.kan`、`laws` 和 `Substitution.Stable.From.substitute`，无需参数限制可逆 |
| [Reversible.Local](Cartesian/Reversible.agda) | 每个参数限制映射都是等价，纯结果族满足 `Displayed` 限制律 | `ProductAt` 给出表示，直接得到 `Pi.kan`。返回值可有高阶相等。[Switch.Reindex](Cartesian/FunctionExamples.agda) 给出这种表示下的独立代入实例 |
| [Components.Responses.Present](Cartesian/Components.agda) | 开放实参按稳定标签分成连通分支，每个标签都有局部代表，返回族通过标签给出 | 构造 `Product`，允许参数限制不可逆和任意高阶返回值。[Profiles.Higher](Cartesian/Profiles.agda) 复用 `Pi.kan` 并验证独立代入 |
| [Generic.Represent](Cartesian/Generic.agda) | 整个开放查询能经生成元分解，返回族满足 `Displayed` 限制律 | 构造 `Product`。允许高阶返回族随填充坐标、环境和实参变化 |

第一种表示在当前立方体 w 记录所有后续限制 f、所有局部实参 x 的回答 `g(f, x)`。沿 h 限制这个函数时，用复合 `h ∙ f` 查询原函数，无需求 x 的原像。这里的集合条件针对单个立方体上的外部相等。立方体之间仍可以有非平凡的内部路径。对所有名字集量化会提高 Agda 的表示层级，这里没有证明宇宙缩小。

第三种表示把开放实参视为图的顶点，能由限制得到的实参之间连一条边。`Classes.connected` 要求同标签的顶点可用有限条边连接，遍历时可以逆向经过边。[Components](Cartesian/Components.agda) 的 `Abstract.follows` 沿这些边运输计算结果。逆向遍历用的是相等路径的逆，不要求反求实参。标签之间的相等证据唯一。标签对应的返回值以及计算记录都无需满足这个条件。

[Profiles.Connected](Cartesian/Profiles.agda) 为下文的探针参数给出具体构造。加入两个独立的新维度，一个选择实参的完整取值或常值代表，另一个确定原来的应用位置。这样即使某个实参没有原像，它也能与代表相连。`Higher.Instance.whole` 在随维度翻转表示的参数上使用原来的反向运输和正向填充。`Higher.Reindex.substitute` 允许合并、丢弃和加入维度。函数由每个标签的完整回答表示，编码类型沿维度不变。由新鲜维度引理 `Responses.constant` 可知，这种编码上的任意合法填充都与起点相等。

### 逐点判等的反例

[Collision](Cartesian/Collision.agda) 用一个限制映射把 `false`、`true` 都送到唯一的新实参 `tt`。限制前，两边只返回一个标记。限制后，返回类型是小类型宇宙。第一个标记变为给定的小类型 Y，第二个标记变为 Bool。两条限制路径到达同一次新应用。

```text
false ↦ token  ↦  Y     ──╲
                            g(tt)
true  ↦ token  ↦  Bool  ──╱
```

[Transition](Cartesian/Transition.agda) 证明这个参数域的限制律、Kan 结构和任意代入律，并为纯返回族给出 `Displayed`、上下文填充及其稳定性。选任意路径 `p : Y ≡ Bool`，就能构造一个只做返回的开放程序。所有应用的值都与 p 无关，相容路径却要用到 p。

如果对每个 Y 都能实现旧的 `Kripke.Product`，由抽象和 β 律可将这个程序表示为函数。由 `separate`，同一个 Y 下不同 p 得到相等的函数。观察两个旧应用的第一步，再比较它们到新应用的两条路径，就得到一个选择器 `pick Y : (Y ≡ Bool) → (Y ≡ Bool)`，其输出与输入路径无关。然而，路径归纳给出下式。

```text
pick Y p · (pick Bool refl)⁻¹ ≡ p
```

因此小类型宇宙中以 Bool 为基点的所有自环都应等于恒等路径。[Cubical.Guarded.no-uniform-product](Cubical/Guarded.agda) 用取反自环给出矛盾。该结论针对统一实现旧接口的要求，涵盖任何函数编码方式。它没有排除携带相容路径的新表示。

### 把相容路径放进函数

[Square.Pi](Cartesian/Square.agda) 对任意一次参数限制 `r : A₀ → A₁`，任意两族返回值及其限制 `s x : B₀(x) → B₁(r x)`，构造保留相容路径的依赖函数。记 T 为受保护计算，`T(s x)` 把返回值限制提升到整条计算记录。在正式发生限制之前，函数包含三项数据。

```text
f : (x : A₀) → T(B₀(x))
g : (y : A₁) → T(B₁(y))
h : (x : A₀) → T(s x)(f x) ≡ g(r x)
```

限制后保留 g。限制前比较函数时，h 也参与比较。`Pi.Context.beta` 和 `eta` 在任意额外参数图 Z 下证明抽象和应用互逆，包括路径 h 的运输。[RuntimeArrow.TraceMap](Cartesian/RuntimeArrow.agda) 与 `TraceLaws` 在每个观察深度处理返回、静默和请求，保留截短等式。`Programs.Local` 证明两种计算记录可以往返，并证明应用与限制交换。

`Pi.Over.whole` 对整个函数对象给出 `Kan`，`Reindex.substitute` 比较任意维度代入前后的独立填充。这里采用两阶段图。任意环境限制可以触发从第一阶段到第二阶段的转换，之后保持在第二阶段。同一环境内，图的取值不随填充坐标变化，所以用起点给出填充值，再借助新鲜维度证明每道侧面。此结论覆盖完整的盒子和代入定律，尚未构造任意多次非平凡限制复合所需的高阶相容数据。

[Collision.Test.Example](Cartesian/Collision.agda) 把两条不同路径带入同一个限制模型。`same-answers` 证明所有环境中的应用结果相等。[Cubical.Guarded.NonInvertible.distinct-fills](Cubical/Guarded.agda) 证明取恒等路径和取反自环得到的整函数仍可区分。代入到合并点后，`same-after` 和 `after` 分别证明限制结果相等、独立重新填充满足新侧面。

两次限制为什么还需要新条件？设参数限制为 r、u，计算记录的限制分别为 R、U。假设复合映射逐字相同，直接限制和逐步限制之间仍要给出一条路径。

```text
h_(u ∘ r)(x) ≡ cong U (h_r(x)) · h_u(r x)
```

两边都是从限制后的旧回答到最终回答的路径。若复合律只给出等式，还要先沿复合律运输，使两端类型一致。三次限制有两种组合上述等式的次序，需要继续比较它们。仅有 [Operation.runs](Cartesian/Kripke.agda) 对每次限制各给一条路径，无法直接读出这些比较。

### 三次限制就能检验复合相干性

[Associativity](Cartesian/Associativity.agda) 让三个自由名字依次取 0。第一次限制把两个实参合并，并将两个返回标记都送到小类型宇宙中的 Bool。后两次保留这个回答。令 f、g、h 为这三次限制，c 为比较两次限制与其复合的指定路径。在这个例子中，实参校正和复合两端逐字相同，应满足下面的等式。

```text
cong (push h) c(f,g) · c(g∘f,h) ≡ c(g,h) · c(f,h∘g)
```

原来的比较满足等式。现在保持类型、限制映射、纯填充和独立代入律全部不变，在第一次和第二次标志相继改变、第三次尚未改变时插入一个自环。涉及恒等限制的比较不受影响。新选择仍满足 `Displayed` 的全部字段。上式左边化为插入的自环，右边化为恒等路径。[Cubical.Guarded.ThreeSteps.incompatible](Cubical/Guarded.agda) 取 Bool 的取反自环，排除保留这份指定比较的相干扩张。这个结论允许换回原来的比较，也允许加强纯类型的输入结构。

### 从有限观察到任意阶路径

这里有三个独立的自然数。观察深度决定能看见多少步计算，限制链长度决定做多少次代入，路径阶数决定比较的是对象、路径还是更高的等式。

[Inverse.Limit](Cartesian/Inverse.agda) 在每个立方体上把各层对象 V 和相邻截短 d 组成依赖对。第一项是所有观察，第二项是指定的截短路径。

```text
xₙ : Vₙ
aₙ : dₙ(xₙ₊₁) ≡ xₙ
```

若另一个对象为 (y,b)，在每层给出 pₙ 还缺一项数据。以下两行合起来恰好又是一个相同形式的序列。

```text
pₙ : xₙ ≡ yₙ
aₙ⁻¹ · cong dₙ pₙ₊₁ · bₙ ≡ pₙ
```

[Higher.Paths.code](Cartesian/Higher.agda) 证明该序列与完整对象之间的路径双向互逆。`Cells.classify` 对任意阶数递归应用这一定理，包括截短路径之间的比较。这里无需集合条件，也无需提升自环。[FiniteArrow.Programs.Structure.Along](Cartesian/FiniteArrow.agda) 对任意长度的实际限制链给出逐步限制与直接限制的比较。`realize` 保留相容序列中指定的每条比较路径，`square` 处理两条比较路径之间的等式。若给定的低阶数据不相容，上述等价本身不会生成缺失的高阶证据。

完整填充还有一组独立的充分条件。

- 每层有限函数对象有自己的限制律和 Kan 结构。截短与限制交换，匹配边界的填充与截短交换。
- 每个截短能提升像中实际值的自环。这样可以校正逐层等式，使截短方块交换。`Inverse.Extension.lifts` 给出一种判据，新增数据可以依赖旧值的离散形状。若要保留预先指定的路径，则应使用上面的相容序列。
- `Inverse.Substitute` 对逐层与限制和截短交换、并保持填充的换基，构造代入后的完整盒子并证明独立重算律。

`FiniteArrow.Programs.Apply` 把有限应用组装成真正的 `Runtime.Trace`，并证明应用与限制交换。`Structure.whole` 对整个极限给出 `Kan`。这些定理把问题归约到有限层。任意序列仅凭有应用操作，还不能断定它具有依赖函数的抽象与应用泛性质。

### 允许返回族沿填充坐标变化的构造

[Generic.Generators](Cartesian/Generic.agda) 只约束参数域。在每个 w、t，选一族带开放实参的扩展环境。对任意后续环境 v 及其实参 x，要求下式两边构成等价。

```text
(生成元 u, 从 u 到 (v,x) 的限制步骤)  ≃  从 (w,t) 到 v 的维度代入
```

从左到右先进入扩展环境，再做给定的限制。反向操作接收整个查询，包括最终实参 x。它无需求 x 在 w 中的原像。`Generic.Choices` 固定查询后，证明包含复合等式在内的分解空间可缩，任意阶的平行比较都能继续填充。沿求值映射把这些比较送入实际回答。这里可缩的是分解空间，回答自己的自环得以保留。

[GenericArrow.Build](Cartesian/GenericArrow.agda) 在每个生成元记录完整计算。输入为参数限制律、参数运输、上述生成元、返回族的 `Displayed` 限制律，以及同一返回族的相容纯填充。B 可以同时依赖环境、填充坐标和实参。没有要求它由稳定标签决定、取值为集合或沿坐标固定。

- `Fin.represent` 和 `All.represent` 分别构造每个有限层和完整计算的函数表示，含抽象及 β 律。逐点提升截短自环，再用 `Stages.preserve` 证明有限填充与截短交换。`Fill.whole` 和 `Fill.direct` 分别在两种表示中给出完整 Kan 结构。
- `expand`、`collect` 双向互逆，`evaluates` 比较两种表示的实际应用。`Full.classify` 将任意阶路径的等价用于完整函数，`Query.answer-at` 对任意长度的限制链比较实际应用与分解后的回答。
- [GenericSubstitution](Cartesian/GenericSubstitution.agda) 在拉回后重新选择生成元，沿原来的参数运输拉回。给定拉回族的限制律和匹配的纯填充，构造换基映射并证明直接表示的 `uniform` 与 `substitute`。

[Variable](Cartesian/Variable.agda) 用新鲜维度验证分解。新参数可以没有原像，之后也能与 0 合并。该例检查开放上下文和参数运输，没有断言区间本身是 Kan 类型。[Cubical.Guarded.no-generators](Cubical/Guarded.agda) 证明前述两个布尔实参合并的参数域在任何层级都没有这组生成元。它仍有保留路径的两阶段表示。

### 用限制链构造相干依赖积

[CoherentArrow.Build](Cartesian/CoherentArrow.agda) 去掉了参数域的生成元条件。代价是要把纯返回族表示为一整族立方体，并在这份表示上提供稳定的纯填充。这里区分两个坐标。Spore 的填充坐标 t 可以改变参数和返回类型。辅助立方体 U 用来探测返回值之间的路径、方块及更高维单元。固定 U 时，单元的外部相等证据唯一。改变 U 后可以看见同一顶点上的不同自环。

#### 链与面

构造借鉴 Coquand、Ruch 和 Sattler 的[同伦下降数据](https://arxiv.org/abs/1912.10407)（第 3 节）。这里用每步一个辅助坐标的规则，直接验证下面的性质。没有假定它与论文的模型等价。

取一个查询 a。[Strings](Cartesian/Strings.agda) 中的 `Code a` 在每个辅助代入和每条非空限制链上给出末点的单元。第一步 f 选择后续查询，再走 n 步得到 n 个辅助坐标。举两步的例子。

```text
a ─f→ b ─g→ c ─h→ d

u(f ; r,g ; s,h) ∈ B(d)
r = 0     u(g∘f ; s,h)
r = 1     B(h∘g)(u(f))
s = 0     u(f ; r,h∘g)
s = 1     B(h)(u(f ; r,g))
```

`skip` 删除一个节点，`stop` 在该节点停止并沿剩余限制发送回答，`under` 让规则适用于任意深度。整张方块的所有面共用同一份数据。任意多次删面、重命名、合并坐标和取端点都可以继续进行。限制一个回答只需在第一步前复合。`Probes.resolved` 证明两个方向的作用都满足恒等律、复合律，并且彼此交换。

`Resolve.embed` 把严格作用的纯值送入所有维数，无需逐阶指定比较。`beta` 证明读回原值。`Deform.path` 在首部插入带新坐标的恒等步骤，在单个查询处连接任意相干回答和读回后再嵌入的回答。它没有给出整族截面的自然收缩，因此不能用一个顶点替换整个函数。

#### 受保护计算与依赖积

[Descent](Cartesian/Descent.agda) 把单元和共同面的相等条件组织为极限。对任意连通的这种图，令 Tₙ 表示 n 步观察，T 表示完整计算。以下两式中的 D 在右侧按同一组限制链和面作用于计算。

```text
Tₙ(D B) ≃ D(Tₙ B)
T (D B) ≃ D(T B)
```

[TraceLimit.Commuting](Cartesian/TraceLimit.agda) 的 `finite` 和 `whole` 分别证明这两项双向还原。它们适用于任意连通图，顶点的返回值和边上的比较路径都可有高阶结构。`Chains.Over.connected` 用新鲜辅助坐标把任意链连到恒等步骤。[Leaves](Cartesian/Leaves.agda) 先将记录分成控制树和返回位置的标签。[ConnectedLimit](Cartesian/ConnectedLimit.agda) 用连通性确定全图共有的控制树，再对每个返回位置组装整张图的值和边路径。构造不运行请求。`Strings.Cells` 仍有自身的集合前提。

[CoherentArrow](Cartesian/CoherentArrow.agda) 的 `actual` 选取所有局部实参和实际限制作为索引。在这个实例中要求参数的外部单元为集合，借此比较实参校正证明。也可通过满足恒等与复合律的 `Chart` 映射到较小的图。任意参数限制都无需逆或生成元。返回单元可同时依赖环境、t 和实参。

- `rep` 和 `moves` 把实际的 `Runtime.Trace` 转成整族相容计算，并证明沿任意限制取值等于给链添加前缀。[Currying](Cartesian/Currying.agda) 的 `With.adjunction` 在任意额外参数线下证明抽象和应用互逆。等式比较每条链的完整数据。
- 给定参数限制律、参数运输和相干纯族 D B 上的 `Over.Filling` 与 `Compare.Preserved`，`K.whole` 构造整个运行时函数的 Cartesian Kan 结构。`K.Reindex.Again` 在拉回的参数运输和匹配的纯填充下给出 `uniform` 和 `substitute`。换基拉回整份表示，未证明换基后从头构造另一份下降表示会自动等价。

#### 无生成元的检验与界限

[Holonomy](Cartesian/Holonomy.agda) 复用 `Bool → Unit` 合并参数的模型。旧端的边只能标 0，新端用模 2 加法记录沿边的翻转。`Test.same-values` 证明两个程序所有普通返回值相等。`merged-at` 证明合并后连相干数据也相等。合并前，一个程序给两条分支都标 0，另一个只改变其中一条。`Square.impossible` 证明在保持共同终点的条件下，没有同时连接两对边的方块。`Test.distinct` 证明从同一起点坐标分别填充两个函数盒后，在任意目标坐标仍可区分。这里同时给出了相干纯填充和合并处的独立代入实例。

[Cubical.Guarded.no-single-cell](Cubical/Guarded.agda) 排除了小类型宇宙经单个外部集合逐值还原的可能。把所有维数一起考虑时，要区分给定一套外部立方体、在元理论内部统一选择这套立方体，以及让每个单元本身保留高阶路径。

### 高阶纯类型和单一类型宇宙

以下结论使用两种不同的立方体表示。先看直接覆盖整个环境和填充坐标的一种。给定带两端的可缩类型 I，记 `Shape V = V → I`。[FamilySpace](Cartesian/FamilySpace.agda) 对任意名字集 X 和任意高阶族 F 作如下解释。

```text
Θ         = Shape X × I
F         : Θ → Set i
local(w,t,p) = (p 对环境 w 的赋值, p 对坐标 t 的赋值)
El F w t  = (p : Shape (Names w)) → F (local(w,t,p))
```

限制一个截面时，先沿名字代入预合成，再沿底空间里的比较路径运输。底空间 Θ 可缩，所以同一对点之间的路径相等。纤维 F 的路径可以任意复杂。`Family.represent` 在给定赋值处把截面空间和那一点的纤维互相还原。`Higher.cells` 对指定边界逐阶给出相应等价。

- [Uniform.SectionsOf.tube](Cartesian/Uniform.agda) 从与限制相容的截面构造起点和侧面。`AxisTransport` 给出从盒子构造填充的充分条件。起点与目标重合时运输保持原值，运输与限制交换，对新鲜坐标上的同一截面求值时，从起点的值运输到目标恰好得到目标的值。[FamilySpace](Cartesian/FamilySpace.agda) 和 [Directed](Cartesian/Directed.agda) 分别验证这些条件。`whole` 用起点的运输给出整条填充，`determined` 证明同一盒子的任意填充逐点相等。这里没有要求证明字段相等，也没有要求所有 Kan 类型都满足这三个条件。
- `Reindex` 分别构造原来的族和代入后的族。`ChangeTube.image` 把填充映到起点和侧面匹配的新盒子，覆盖代入后才生效的侧面。`by-uniqueness` 用目标中的逐点唯一性比较映射结果与独立重算。
- `Universe.U` 对常值族 `Set i` 应用同一个构造，因而也有 `whole`。它在带一个新名字的通用立方体上的单元就是 `Code X`。`round` 将这种代码与整族 `Θ → Set i` 双向还原。`AllOrders` 保留所有阶的等式，`PullCode.stable` 验证实际限制代码与重新编码交换。

[Cubical.Singular](Cubical/Singular.agda) 用带两端和一条路径的高阶归纳区间实现 I。`Lines.relative` 保留指定端点和依赖路径，`Fresh.edge` 把多一个坐标的立方体读成两张面和其间的路径。例子 `CartesianFlip.flipped` 在两端类型均为 Bool 的取反路径上填空侧面盒，把 true 运成 false。这里用到的区间交只出现在元模型中。

#### 内部依赖运行时箭头

[InternalArrow](Cartesian/InternalArrow.agda) 在同一个模型里，直接对任意 A、B 形成函数族。固定小协议 S，命令为集合。T 是 [Traces.Trees.Program](Cartesian/Traces.agda) 中带所有观察和截短路径的 `Runtime.Trace`。

```text
A : Θ → Set i
B : (a : Θ) → A a → Set j

(a : Θ) ↦ ((x : A a) → T (B a x)) : Set (i ⊔ j)
```

`For.code` 使用上述宇宙，解码按定义得到这个箭头。`whole` 给出完整 Cartesian 填充。`Again.code-change` 和 `Again.substitute` 分别比较代码和填充值。这里不需要参数生成元、纤维为集合的假设或外部 `Product` 实例。

`natural-call` 验证应用与限制交换。`apply-fill` 从函数运输推导前述反向运参、沿实参路径正向运输结果、校正终点的公式。`transport-program` 证明运输完整计算等于映射返回值。它保留静默和请求，对每种回复继续映射。`diverge` 给出永不返回的空类型计算，`no-force` 因此排除统一取出纯值的函数。

**适用边界**在于这个表示中每次限制都有同伦逆（`Family.restriction-iso`）。例如，将两个名字合并时，底层代入可以没有逆，截面空间上的限制仍是等价。[Cubical.Guarded.NoEmbedding](Cubical/Guarded.agda) 证明只要求在合并前能读回实参、写入与那次限制交换，也无法把 `Bool → Unit` 合并图嵌入这种表示。若可嵌入，反向运输同一个 Unit 的像再读回，就会同时得到 false 和 true。

#### 保留已有的外部参数图

另一种做法保留外部参数、限制和填充坐标，只把返回值换成高阶立方体 `Shape V → B(w,t,x)`。

- [Singular](Cartesian/Singular.agda) 的 `Lift.fill-power` 在每个探测点投影整个带作用域的盒子，再调用原有的纯填充。`ChangeProbe` 允许同时变换环境、作用域、返回族和辅助名字。常值嵌入和求值都保持填充。`reflect` 可由任意带点的幂的填充构造原填充，`Stable.Given.recover` 证明提升后读回的答案与原答案相等。
- [Exponential.Transform](Cartesian/Exponential.agda) 将保持填充的返回映射提升到每层观察和完整计算。[SingularArrow](Cartesian/SingularArrow.agda) 的 `trace`、`Higher`、`Fill.embed` 和 `Fill.evaluate` 给出计算的双向还原、任意阶路径比较及两个方向的填充保持。`Fill.Reindex.Again.full` 允许同时改变环境和探测坐标。
- 已有 `Product` 时，`Transfer` 传递抽象、应用、β 律和外延性。`Fill.Represented.compare` 证明独立构造的两个函数填充给出相等答案。反向也能传递 `Product`，因此 [ProbedCollision.impossible](Cubical/Guarded.agda) 排除了仅靠这个变换就为所有合并图构造按应用值判等的函数表示。

#### 为什么不能统一改用集合值单元

[Cubical.Presentation](Cubical/Presentation.agda) 的 `Tables.one` 检查了 [Strings.Cells](Cartesian/Strings.agda) 的全部字段。固定索引 C 和层级 j，任意两张表之间的等式构成集合。单元是集合，两集合间的等价构成集合。指定单元以后，两种作用的选择构成集合，各条定律是命题。即使允许任意多维探测，这一结论仍成立。

在含单价性和小圆周的 Cubical Agda 模型中，`Tables.impossible` 排除以下四项同时存在，哪怕解码空间具有任意高阶路径。

```text
code    : Set → Cells C j
Realize : Cells C j → Set l
write   : (X : Set) → X → Realize (code X)
read    : (X : Set) → Realize (code X) → X
          对所有 X 和 x 满足 read X (write X x) ≡ x
```

圆周上有一条从恒等自等价到自身的路径，在基点求值可检测出绕行一周。沿类型等式做归纳，若上述还原存在，这个求值就会经由代码的自环空间分解。该空间是集合，绕行会被迫等于静止，与布尔取反覆盖矛盾。`equipped` 说明增加任意集合值的附加选择仍有同一问题。

此反例针对元理论内部的统一编码，允许外部逐个构造模型。关于单价宇宙的高阶路径可参照 [Kraus 与 Sattler](https://arxiv.org/abs/1311.4002)。[Awodey 等人的等变 Cartesian 立方集模型](https://arxiv.org/abs/2406.18497) 则在外部预层上建立模型结构。这里没有证明 Spore 的盒子与该模型的纤维化条件等价。

[新的几种表示](Cartesian/README.md#其他限制图)直接保留高阶数据。自由图和有分层匹配数据的图各有独立构造。[带局部读数的宇宙](Cartesian/README.md#同一层级如何容纳运行时箭头)还给出依赖积、依赖对、两种相等与 `Glue` 的共同解释。尚未将任意外部限制图都重建为这样的模型，也未从 `power` 推导 [CoherentArrow](Cartesian/CoherentArrow.agda) 中 `D B` 的一般填充。

### 实例和限制

[Probe](Cartesian/Probe.agda) 构造一个满足 `Kan` 及任意代入律的参数域。一条线在两个端点都回答 `false`，保留自由维度时回答 `true`。`no-extension` 证明这条线无法由无维度的输入弱化得到。`Moving.on-new-wall` 将两个不同的名字合并，对任意函数盒证明重算后满足新生效的对角侧面。`boundary` 以无限静默程序给出可用的盒子，`no-force` 用这条新出现的实参及其空返回类型排除统一提取纯值。

[Cubical.Probes.Moving](Cubical/Probes.agda) 用第二种表示让一个返回纤维为小类型宇宙。取反自环证明这个纤维不满足第一种表示使用的集合条件。[Cubical.Guarded.Witnesses.not-unique](Cubical/Guarded.agda) 进一步证明，始终返回 Bool 的同一个原始操作可以携带两份可区分的自然性证明。因此不能把 `Maps.Unique` 无条件推广到高阶元理论。

[ArrowExamples.ByBit](Cartesian/ArrowExamples.agda) 用会翻转表示的布尔参数选择两个任意类型，并对所有维度代入证明 `Direct`。`Demo` 取两个返回类型为闭包机状态和空类型。目标端的 `false` 对应起点的 `true`，运行上述七步后返回的程序。`true` 对应起点的 `false`，永远静默。`ran` 和 `silent` 比较任意深度的观察。`no-certificate` 排除静默分支的终止证书，`no-force` 利用空纤维排除对所有输入都能从计算中取出纯值的函数。

[Cubical.Guarded.Decode](Cubical/Guarded.agda) 在固定参数域上验证 `(X : Set) → T(X)` 的完整填充。若仅凭逐点相等就允许任意参数线，`bad` 可让同一个 Bool 在右端的恒等代入沿取反自环运输。此时从左端填充到右端会要求存在取反的不动点。`no-unrestricted` 排除了这种填充。这条参数线违反恒等相干性。反例说明逐纤维有填充仍不足以保证上述纯结构，并未排除相干的依赖类型族。

[Cubical.Probes.NewInput](Cubical/Probes.agda) 用第三种表示让没有原像的实参自身返回小类型宇宙，并验证这个返回纤维具有非平凡自环。

以上结论是模型中的等式。[侧面语法和定义归约](Cartesian/README.md#从侧面语法到内核计算)另外验证了带普通项转换推导、局部依赖分支和维度投影的片段。[空列表示例](Cartesian/README.md#按面推断空列表的元素类型)从一份 `empty()` 生成各子句的赋型推导，证明后续代入的一致性，并说明空面上重新推断的限制。[依赖调用](Cartesian/README.md#从隐式调用到依赖应用)从声明和实参共同恢复隐式类型与值，按绑定顺序重建依赖应用，并为返回空列表、已绑定值或两个先前值之间的等式证明的一阶声明生成内核解释，证明转换保义。

[嵌套调用](Cartesian/README.md#嵌套调用和转换判定)将这些推导递归应用于参数类型、实参、结果类型和侧面，保留每个位置的未归约表达式。[转换判定](Inference/Conversion.agda)给出该一阶片段的规范形判据，[有限深度比较](Inference/Comparison.agda)另行解释可能的深度不足。[对照 Rust 检查器](Cartesian/README.md#对照-rust-检查器)展示如何从两个实际位置取出转换及后续代入的保义证明，并将调用对应到原定义的开放函数体。[模式匹配与高阶递归](Cartesian/README.md#模式匹配与高阶递归)进一步从分支、实际调用边和独立的见证实参构造数据上的 `Id` 推导。[依赖字段和消去动机](Cartesian/README.md#依赖字段和消去动机)在任意良型的内核动机下构造消去项，并从选定的声明和源码分支恢复字段类型、实际调用及返回类型的计算。全语言的源码保义性仍需验证。`S-purity` 和 `S-path` 保持不变。
