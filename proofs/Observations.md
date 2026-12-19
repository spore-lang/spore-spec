# 复核 Rust 观察

本页说明如何从 Rust 编译器取得实际观察，交给 Agda 和[符合性协议](../spec/conformance/protocol.md)分别复核。源码观察器只接收 Spore 源码、所需阶段、包上下文与绑定名。事件宿主另行接收三条消息，资源宿主运行固定的应用。预期判断、参考结果和证明项只出现在观察器之外。

## 既有基线与当前回放

- Rust [#171](https://github.com/spore-lang/spore/pull/171) 的 [`5cc330a`](https://github.com/spore-lang/spore/commit/5cc330a2f69d84ed58189ea9362fbea596117156) 从[本仓库的标准库快照](https://github.com/spore-lang/spore-spec/tree/4b7dbd014a01140f81f21ea2c9374962787d7d6b/spec/stdlib)逐字嵌入三个模块。该提交同时提供[源码观察器](https://github.com/spore-lang/spore/blob/5cc330a2f69d84ed58189ea9362fbea596117156/crates/sporec-driver/examples/observe.rs)、[事件宿主](https://github.com/spore-lang/spore/blob/5cc330a2f69d84ed58189ea9362fbea596117156/crates/sporec-driver/examples/platform_events.rs)和[资源与计时宿主](https://github.com/spore-lang/spore/blob/5cc330a2f69d84ed58189ea9362fbea596117156/crates/sporec-driver/examples/platform_resources.rs)。
- 规范 [#60](https://github.com/spore-lang/spore-spec/pull/60) 在同一工作区提供[案例](../spec/conformance/cases)、回放器和证明。1,220 个案例产生 2,275 项判定，其中语法 1,220、静态 821、动态 232、契约 2，均通过。重新读取观察文件独立判定，2,275 项均通过。
- [`task-nested`](../spec/conformance/cases/static/accept/task-nested.sp) 只写 `import task;`。返回类型通过 `task.Task` 访问模块，函数体内再用 `let task = delta;` 遮蔽模块名，验证任务块的固定展开。

上面两项提交的数字只描述当时的核验结果。当前回放还包含进程、实例授权与连续来源。将 `rust` 指向带 `spore-batch` 的 Rust 工作区，以下命令从本规范仓库的根目录执行。

## 准备观察器

```sh
rust=../spore
revision=$(git -C "$rust" rev-parse HEAD)
mkdir -p .artifacts
cargo build --locked --manifest-path "$rust/Cargo.toml" -p sporec-driver \
  --example observe --example platform_events --example platform_resources --target-dir "$PWD/.artifacts/rust"
observer="$PWD/.artifacts/rust/debug/examples/observe"
events="$PWD/.artifacts/rust/debug/examples/platform_events"
resources="$PWD/.artifacts/rust/debug/examples/platform_resources"
cargo build --locked --manifest-path "$rust/Cargo.toml" -p spore-batch \
  --example report --target-dir "$PWD/.artifacts/rust"
report="$PWD/.artifacts/rust/debug/examples/report"
```

`report` 仅适用于 Unix，会通过显式授权的 `/bin/cat` 传输四个字节，再在两个工作线程上计算平方和。在其他平台上可以跳过该构建命令与 `--batch-report`。

## 运行设计对照程序

从本工作区执行下面的命令。文件协议是数字模拟，不请求真实的文件权限。

```sh
cargo run --locked --manifest-path "$rust/Cargo.toml" -p spore -- \
  run "$PWD/tests/observers/decisions.sp"
```

[`decisions.sp`](../tests/observers/decisions.sp) 的结果为 `((10, 20), (10, 10), (125, 2), (15, 1), (15, 1), (12, 2), (0, 2))`。前两对都使用有效的新票，分别交付了正确和错误的内容。另行执行的 `replayed()` 重放旧票，回放器先检查原型按驱动错误拒绝了这次恢复。中间三对记录 D3 的清理顺序与最终值。末两对展示 D4 的立即执行和返回任务。`deferred()` 先记录外层执行的日志 0，随后执行返回的任务得到 2。七对结果都交给 Agda 复核。详见[设计复核](DesignReview.md)。

## 用 Agda 复核实际结果

```sh
mise exec github:agda/agda@2.9.0 -- uv run --frozen python \
  tests/replay_rust.py --observer "$observer" --spec spec \
  --platform-events "$events" --platform-resources "$resources" --batch-report "$report"
```

[回放器](../tests/replay_rust.py)仅允许严格解析的整数、定长元组、整数列表、十进制消息和枚举事件进入临时 Agda 模块。期望的标量列表由输入字符串计算，证明名来自固定的回放方案。检查使用 `--safe --without-K --no-libraries --warning=error`，关闭接口缓存。

| 组数 | 输入与可观察量 | 核验 |
| --- | --- | --- |
| 72 | 正、负与零被除数，正负非零除数 | 实际商余与任意满足欧几里得规约的结果一致。[Division](Replay.agda) |
| 10 | 空串、嵌入 NUL、宽度与标量边界、不同重音写法、混合文字 | 分别核验标量序列和每个编码字节。[独立编码函数](Platform/Encoding.agda)与库实现模型逐字节一致。 |
| 4 | 空列表和多步事件流 | 纯状态机的最终状态等于模型折叠的结果。[MachineReplay](Replay.agda) |
| 4 | 直接匹配、换臂、先构造值、带 `await` 的判断 | 提交日志是从首项开始的连续前缀，结果符合有序选择。[TupleReplay](Replay.agda) |
| 2 | 连续提交同一请求，第二次返回 20 或 10 | [Reads](Task/Submission.agda)证明首张票已失效，第二张票可交付观测到的内容。 |
| 5 | 读取内容、返回句柄、闭包携带句柄、顺序请求和返回任务 | [ScopeReplay](Replay.agda) 核验串行轨迹与最终值，并证明这些轨迹产生的结果与 `Task.Structured.sequential` 一致。 |
| 4 | 嵌套正常退出、嵌套取消、取消时获取已完成或尚未完成 | 实测日志与[清理转换](Task/Cancellation.agda)逐项相等。已完成的获取有对应释放，外层恢复的时机正确。 |
| 1 | [读取并交付计划](../spec/conformance/cases/dynamic/ok/task-request-then.sp) | [Stages](Replay.agda)核对交付日志 125、运行后日志 1253 和结果 3。 |
| 6 | [竞争案例](../spec/conformance/cases/dynamic/ok/task-race-order.sp)中的六个入口 | [ToolTimer](Task/Race.agda)独立计算提交、清理、取消确认和最终胜者，依次得到 1、291、1271、12791、1292、12872。 |
| 1 | 事件宿主交错发送三条消息 | [实例投影](Platform/Instances.agda)给出 A 的消息为 `["1","3"]`，B 的消息为 `["2"]`。`suspended-output` 证明前两次调用在恢复过程中任意交错，完成后 A 再写入第三条，仍得到同一对缓冲区。 |
| 1 | 内存资源和计时器 | [MemoryClock](Platform/Services.agda)核对八项事件、两次失效、字节 `[20, 0, 255]` 和结果 320。 |
| 2 | [应用实例授权](../spec/conformance/cases/dynamic/ok/process-instance-policy.sp) | [PolicyReplay](Platform/Process.agda)核对同一计划、立即执行、直接请求和实际启动次数。 |
| 5 | [按需读取](../spec/conformance/cases/dynamic/ok/task-stream.sp) | [StreamReplay](Replay.agda)核对零次读取、达到限额、提前结束、取消与重复执行的值和日志。 |
| 1 | 真实进程和两个计算请求 | [Report](Platform/Process.agda)核对总值，证明两项计算按输入顺序汇总。仅回放报表结果，操作系统行为由宿主测试检查。 |

只传 `--observer` 可回放基础的 101 组。`--spec` 增加 14 组，三种宿主各增加一组，共 118 组。竞争轨迹中，1 与 2 表示工具与计时器的提交，7 表示释放，9 表示取消成功，8 表示取消时发现获取已经完成。末位单独表示胜者。比如 12872 要在收到已获取的确认后释放工具资源，才向外返回计时器的结果 2。

[任务程序](../tests/observers/structured.sp)预先安排完成顺序。元组日志记录实际提交的请求，末项为返回值。清理日志在获取应答、提交清理和进入外层续接时记录事件。分别编码为 `2r + 1`、`2r + 2` 和 `0`。回放器只解码事件，不排序、不去重。模型没有覆盖任意调度器、违约驱动或进程中断。

负向核验对已取得的观察值逐一改动。把计划的交付日志提前、改错执行日志、替换单个标量或单个编码字节、把第二次读取的 20 改成 10、把失效读改成成功、漏记一次关闭、改动一个非文本字节或把结果 320 改成 203，九次均被 Agda 拒绝。另对八组新观察逐一更改授权结果、启动数、读取日志、清理记录、重跑记录或报表数值，也均被拒绝。这些改动只施加在临时回放模块中。

## 可选的全标量比对

在上述回放命令末尾添加 `--all-scalars`，可额外核验 Rust 编译器对所有 Unicode 标量的处理。建议为这个步骤构建发布版观察器。

```sh
cargo build --release --locked --manifest-path "$rust/Cargo.toml" \
  -p sporec-driver --example observe --target-dir "$PWD/.artifacts/rust"
mise exec github:agda/agda@2.9.0 -- uv run --frozen python tests/replay_rust.py \
  --observer "$PWD/.artifacts/rust/release/examples/observe" --spec spec \
  --platform-events "$events" --platform-resources "$resources" --batch-report "$report" --all-scalars
```

跳过代理码位区间，将 1,112,064 个标量依序分成 272 批，每批最多 4,096 个。每批分别检查 `Str.scalars` 给出的整数和 `os.Path.from_text` 给出的字节。实际标量均与输入一致，4,382,592 个输出字节逐一与 Python 的 UTF-8 编码相同。这是对编译器的额外测试，独立于 118 组 Agda 回放。证明对任意长度序列的结论仍以[标量遍历契约](Platform/Encoding.agda)为前提。

## 运行符合性适配器

[适配器](../tests/rust_observer.py)保留源文件和文法散列，按[试验实现目录](../tests/observers/spore-next.toml)判定。二次复核也显式传入这个实现目录。直接调用默认 `spore-conform check` 会去规范的正式目录查找尚未登记的原型。

```sh
result="$PWD/.artifacts/result.json"
catalog="$PWD/tests/observers"
uv run --frozen python tests/rust_observer.py --observer "$observer" \
  --revision "$revision" --spec spec --output "$result"
uv run --frozen python - "$result" "$catalog" <<'PY'
from collections import Counter
from pathlib import Path
from sys import argv
from spore_spec.conformance.evidence import check_evidence_files

answers = check_evidence_files([Path(argv[1])], implementations_root=Path(argv[2]))
counts = Counter(answer.status for answer in answers)
print(counts)
if not answers or set(counts) != {"pass"}:
    raise SystemExit(1)
PY
```

上述检查均不向规范登记观察。118 组具体程序回放和按案例判断的符合性结果有不同的计数单位。两者都不能推出 Rust 编译器对任意源码的保型性。
