# Spore 的 Agda 模型与证明

这里用 Agda 研究 Spore 的元理论和运行时语义。例如，[纯核心一致性定理](Consistency.agda)证明，在模型的空上下文中无法构造空类型的项。用户写在 `.sp` 文件里的证明由 Spore 编译器直接检查，不会翻译成 Agda。

模型还覆盖纯度隔离、结构化任务与取消清理、平台资源与进程，以及路径和 [Glue](../spec/glue.md)。具体定理与前提见各 `.agda` 模块文件头。

## 运行

使用 Agda 2.9.0 检查本目录的模型与证明：

```sh
mise run test:proofs
```

等价于：

```sh
agda --safe --without-K --no-libraries --warning=error --ignore-interfaces --no-write-interfaces -i proofs proofs/Everything.agda
agda --safe --cubical=no-glue --no-libraries --warning=error --ignore-interfaces --no-write-interfaces -i proofs proofs/Cubical/Everything.agda
agda --safe --no-libraries --warning=error --ignore-interfaces --no-write-interfaces -i proofs proofs/Cubical/Glue.agda
```

## 入口与结构

- [Everything.agda](Everything.agda) — 普通类型论入口，汇总核心一致性（[Consistency.agda](Consistency.agda)）、算术、擦除、推断、宇宙层级、平台契约（`Platform/`）、纯度（`Purity/`）、任务与清理（`Task/`）、视图（`Views/`）及观察回放谓词（[Replay.agda](Replay.agda)）。
- [Cubical/Everything.agda](Cubical/Everything.agda) 在 `--cubical=no-glue` 下验证路径、Kan 运输、身份桥接与纯任务运输。
- [Cubical/Glue.agda](Cubical/Glue.agda) 单独启用 `--cubical`，复用前一入口的相等桥接。由模块自身指定该选项，避免给共享依赖全局开启 Glue。

> [Replay.agda](Replay.agda) 保留给外部编译器回放验证器（`open import Replay`）复用，不依赖任何特定实现仓库。

## 验证边界

- [Arithmetic.DirectedRounding](Arithmetic/DirectedRounding.agda) 验证 [D-float](../spec/semantics.md#d-float) 的定向转换。在排除 NaN 的数值序上，若最近舍入保序且精确保持可表示值，相邻操作返回直接前驱，则按回转比较修正至多一步得到最紧下界。反转次序并用后继得到最紧上界。模型允许无穷与数值相等的两个零，不证明具体位编码、零的符号或硬件满足这些前提。
- [Cubical.Identity](Cubical/Identity.agda) 验证 `Path.funext` 与 `Path.pointwise` 的两个复合都按定义等于输入。该模型把路径归纳定义为运输，因而可从常值族的运输计算律推出归纳的反身计算律；这不为源码中的 `Path.induct` 增加定义归约。
- [Data.Array](Data/Array.agda) 验证 `Array.from_list` 的列表遍历模型：下标等于前缀长度时取出紧随其后的元素；负下标和从列表长度起的所有下标都返回备用值。不涉及实参求值次序或原生存储布局。
- [PathRules.Derived](PathRules.agda) 在给定路径规则的前提下，从可缩性推出任意两点间存在路径，并用两次桥接的往返路径在 `is_set(A)` 和 `Id.is_set(A)` 之间显式转换。这里没有断言任意 A 都满足唯一性，也不把两种证据视为定义相等。
- 证明覆盖模型层推导，不等同于对任意编译器前端、解释器或原生目标代码的整体翻译验证。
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
- 完整 Cartesian Glue 的 Kan 结构、各类构造的代入自然性和全局规范性仍需证明。这里也没有在运行时箭头 `~>` 上建立一般函数外延性或立方填充。
