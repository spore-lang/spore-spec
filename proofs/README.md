# Spore 的 Agda 模型与证明

这里用 Agda 研究 Spore 的元理论和运行时语义。例如，[纯核心一致性定理](Consistency.agda)证明，在模型的空上下文中无法构造空类型的项。用户写在 `.sp` 文件里的证明由 Spore 编译器直接检查，不会翻译成 Agda。

模型还覆盖纯度隔离、结构化任务与取消清理、平台资源与进程，以及 `--cubical=no-glue` 下的路径。具体定理与前提见各 `.agda` 模块文件头。

## 运行

使用 Agda 2.9.0 检查本目录的模型与证明：

```sh
mise run test:proofs
```

等价于：

```sh
agda --safe --without-K --no-libraries --warning=error --ignore-interfaces --no-write-interfaces -i proofs proofs/Everything.agda
agda --safe --cubical=no-glue --no-libraries --warning=error --ignore-interfaces --no-write-interfaces -i proofs proofs/Cubical/Everything.agda
```

## 入口与结构

- [Everything.agda](Everything.agda) — 普通类型论入口，汇总核心一致性（[Consistency.agda](Consistency.agda)）、算术、擦除、推断、宇宙层级、平台契约（`Platform/`）、纯度（`Purity/`）、任务与清理（`Task/`）、视图（`Views/`）及观察回放谓词（[Replay.agda](Replay.agda)）。
- [Cubical/Everything.agda](Cubical/Everything.agda) — 立方原语入口，验证路径、Kan 运输、身份桥接与纯任务运输。

> [Replay.agda](Replay.agda) 保留给外部编译器回放验证器（`open import Replay`）复用，不依赖任何特定实现仓库。

## 验证边界

- [Cubical.Identity](Cubical/Identity.agda) 验证 `Path.funext` 与 `Path.pointwise` 的两个复合都按定义等于输入。该模型把路径归纳定义为运输，因而可从常值族的运输计算律推出归纳的反身计算律；这不为源码中的 `Path.induct` 增加定义归约。
- [PathRules.Derived](PathRules.agda) 在给定路径规则的前提下，从可缩性推出任意两点间存在路径，并用两次桥接的往返路径在 `is_set(A)` 和 `Id.is_set(A)` 之间显式转换。这里没有断言任意 A 都满足唯一性，也不把两种证据视为定义相等。
- 证明覆盖模型层推导，不等同于对任意编译器前端、解释器或原生目标代码的整体翻译验证。
- 清理零泄漏、进程回收与实例隔离依赖宿主履约前提；不覆盖操作系统强制终止或跨共享设备干扰。
- [Task.Pending](Task/Pending.agda) 将清理期间的应答队列与同一次运行的凭证表关联。给定有效初始队列、完成的清理轨迹和逐项核验的应答，`after-cleanup` 证明所有暂存项仍持有原应答、凭证互异。`extract` 证明取消时可单独取走任一项而不改变其余项的次序；`clear` 给出清空有限队列的合法步骤，已取走的凭证不能重新使用。它不证明宿主最终应答或任意嵌套任务与执行器的对应。
- [Task.CleanupDriver](Task/CleanupDriver.agda) 对一次不可中断清理建模。`sound` 从同一次执行导出清理轨迹与凭证核验记录。即使[兄弟分支提交相同请求](../spec/conformance/cases/dynamic/ok/task-cleanup-ticket.sp)，暂存它的应答也不会占用清理的凭证。`completed` 证明有效队列按到达顺序扩展，`retired` 证明本次提交的清理凭证结束后都已失效。驱动按原凭证提供相同顺序的类型正确应答时，`reschedule` 和 `same-trace` 允许在每次应答前插入有限次暂停，保持可见事件、最终凭证表和队列。不证明整个调度器的正确性或宿主进展。
- [Erasure.Guarded](Erasure/Guarded.agda) 研究有兜底臂的有序匹配。主语只求值一次。守卫失败时，下一臂复用主语，不继承本臂的绑定，也不撤销已经发生的操作。`preserves` 证明，擦除成功证据的存储位置、把逐臂试探改为直接跳转，保留了请求顺序和返回值。对同一应答函数和初始状态，`Runs.same-outcome` 证明两边完成的执行即使暂停次数不同，请求、应答、结果和最终状态也相同。不涉及证据推断、按需读取的元组分量或无限执行。
- [Cartesian.Substitution.Applied](Cartesian/Substitution.agda) 证明：若完整纤维上的判断在代入和逐点相等的重命名下稳定，则按实际坐标拉回面、检查每个可达交集的通用点，等价于检查所有满足原面条件的代入。它不证明某个编译器的 Kan 判定满足这些前提。
- [Cartesian.Filling](Cartesian/Filling.agda) 在单个维度环境中，从给定的 `coe` 和各纤维的 `hcom` 推导依赖合成与填充，验证取值、代入后同端点退化和侧面计算。不假设任意类型都配备这些操作，也未证明操作在不同环境之间的自然性。
- 运行时箭头 `~>` 上不建立一般函数外延性或立方填充；完整 Cartesian `coe`/`hcom`/`fhcom` 与全局 Canonicity 仍超出当前模型范围。
