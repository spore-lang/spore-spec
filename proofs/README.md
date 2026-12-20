# Spore 的 Agda 模型与证明

本目录在 Agda 2.9.0 下检查 Spore 纯核心一致性、纯度格隔离、结构化任务与取消零泄漏、平台资源/进程模型及 `--cubical=no-glue` 路径模型。具体定理与前提见各 `.agda` 模块文件头。

## 运行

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

- 证明覆盖模型层推导，不等同于对任意编译器前端、解释器或原生目标代码的整体翻译验证。
- 清理零泄漏、进程回收与实例隔离依赖宿主履约前提；不覆盖操作系统强制终止或跨共享设备干扰。
- [Task.Pending](Task/Pending.agda) 将清理期间的应答队列与同一次运行的凭证表关联。给定有效初始队列、完成的清理轨迹和逐项核验的应答，`after-cleanup` 证明所有暂存项仍持有原应答、凭证互异。`extract` 证明取消时可单独取走任一项而不改变其余项的次序；`clear` 给出清空有限队列的合法步骤，已取走的凭证不能重新使用。它不证明宿主最终应答或任意嵌套任务与执行器的对应。
- 运行时箭头 `~>` 上不建立一般函数外延性或立方填充；完整 Cartesian `coe`/`hcom`/`fhcom` 与全局 Canonicity 仍超出当前模型范围。
