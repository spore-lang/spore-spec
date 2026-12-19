# 复核 Rust 观察

本页说明如何从 Rust 编译器取得实际观察，交给 Agda 和[符合性协议](../spec/conformance/protocol.md)分别复核。源码观察器只接收 Spore 源码、所需阶段、包上下文与绑定名。事件宿主另行接收三条消息。预期判断、参考结果和证明项只出现在观察器之外。

## 核对版本

- Rust [#171](https://github.com/spore-lang/spore/pull/171) 的 [`1453812`](https://github.com/spore-lang/spore/commit/1453812f54b41cd1be724a56ba476bf92f0ea3b9) 支持整模块导入、透明别名归约、`Purity`、`Ref`、元组匹配、结构化任务、平台装配和可暂停的共用执行器。[事件宿主](https://github.com/spore-lang/spore/blob/1453812f54b41cd1be724a56ba476bf92f0ea3b9/crates/sporec-driver/examples/platform_events.rs)对同一应用创建两个实例。
- 规范 [#60](https://github.com/spore-lang/spore-spec/pull/60) 的 [`13240ba`](https://github.com/spore-lang/spore-spec/commit/13240ba14b10aae9fa9dd6a8099093483d637508) 在导入与任务案例上增加了纯连接、拒绝提前调用、入口类型、宿主身份与竞争顺序五个案例。1,210 个案例产生 2,245 项判定，其中语法 1,210、静态 808、动态 225、契约 2，均通过。用该规范版本重新读取观察文件并独立判定，2,245 项均通过。
- [`task-nested`](https://github.com/spore-lang/spore-spec/blob/13240ba14b10aae9fa9dd6a8099093483d637508/spec/conformance/cases/static/accept/task-nested.sp) 只写 `import task;`。返回类型通过 `task.Task` 访问模块，函数体内再用 `let task = delta;` 遮蔽模块名，验证任务块的固定展开。标准库把 `refl` 改成透明的多态 `static` 别名，`builtin-mltt` 和 `identity-path-bridges` 仍检查反身归纳的定义归约。

本证明分支叠在纯核证明上，规范案例在另一条分支。复现上述数字时分别把 `rust` 和 `design` 指向对应版本的工作区，在证明工作区根目录执行以下命令。

## 准备观察器

```sh
rust=../spore
design=/path/to/spec-at-13240ba
revision=$(git -C "$rust" rev-parse HEAD)
mkdir -p .artifacts
cargo build --locked --manifest-path "$rust/Cargo.toml" -p sporec-driver \
  --example observe_next --example platform_events --target-dir "$PWD/.artifacts/rust"
observer="$PWD/.artifacts/rust/debug/examples/observe_next"
events="$PWD/.artifacts/rust/debug/examples/platform_events"
```

## 运行设计对照程序

从本工作区执行下面的命令。文件协议是数字模拟，不请求真实的文件权限。

```sh
cargo run --locked --manifest-path "$rust/Cargo.toml" -p spore -- \
  run --next "$PWD/tests/observers/decisions.sp"
```

[`decisions.sp`](../tests/observers/decisions.sp) 的结果为 `((10, 20), (10, 10), (125, 2), (15, 1), (15, 1), (12, 2), (0, 2))`。前两对是 D1 正常完成和故意重放旧应答的对照。重放违反驱动契约，仅展示原型的检查边界，不作为必须接受的符合性案例。中间三对记录 D3 的清理顺序与最终值。末两对展示 D4 的立即执行和返回任务。`deferred()` 先记录外层执行的日志 0，随后执行返回的任务得到 2。后五对由下面的回放核对。详见[设计复核](DesignReview.md)。

## 用 Agda 复核实际结果

```sh
mise exec github:agda/agda@2.9.0 -- uv run --frozen python \
  tests/replay_rust.py --observer "$observer" --spec "$design/spec" \
  --platform-events "$events"
```

[回放器](../tests/replay_rust.py)只允许通过严格解析的整数、整数对、整数列表和两组十进制消息字符串进入临时 Agda 模块。标量列表由输入字符串计算，证明名来自固定的回放方案。检查使用 `--safe --without-K --no-libraries --warning=error`，关闭接口缓存。

| 组数 | 输入与可观察量 | 核验 |
| --- | --- | --- |
| 72 | 正、负与零被除数，正负非零除数 | 实际商余与任意满足欧几里得规约的结果一致。[Division](Replay.agda) |
| 10 | 空串、嵌入 NUL、宽度与标量边界、不同重音写法、混合文字 | 整个原始字节序列等于[独立编码函数](Platform/Encoding.agda)的结果。 |
| 4 | 空列表和多步事件流 | 纯状态机的最终状态等于模型折叠的结果。[MachineReplay](Replay.agda) |
| 4 | 直接匹配、换臂、先构造值、带 `await` 的判断 | 提交日志是从首项开始的连续前缀，结果符合有序选择。[TupleReplay](Replay.agda) |
| 5 | 读取内容、返回句柄、闭包携带句柄、顺序请求和返回任务 | [ScopeReplay](Replay.agda) 核验串行轨迹与最终值，并证明这些轨迹产生的结果与 `Task.Structured.sequential` 一致。 |
| 4 | 嵌套正常退出、嵌套取消、取消时获取已完成或尚未完成 | 实测日志与[清理转换](Task/Cancellation.agda)逐项相等。已完成的获取有对应释放，外层恢复的时机正确。 |
| 6 | [竞争案例](https://github.com/spore-lang/spore-spec/blob/13240ba14b10aae9fa9dd6a8099093483d637508/spec/conformance/cases/dynamic/ok/task-race-order.sp)中的六个入口 | [ToolTimer](Task/Race.agda)独立计算提交、清理、取消确认和最终胜者，依次得到 1、291、1271、12791、1292、12872。 |
| 1 | 事件宿主交错发送三条消息 | [实例投影](Platform/Instances.agda)给出 A 的消息为 `["1","3"]`，B 的消息为 `["2"]`。`suspended-output` 证明前两次调用在恢复过程中任意交错，完成后 A 再写入第三条，仍得到同一对缓冲区。 |

只传 `--observer` 可回放基础的 99 组。加上 `--spec` 和 `--platform-events` 共 106 组。竞争轨迹中，1 与 2 表示工具与计时器的提交，7 表示释放，9 表示取消成功，8 表示取消时发现获取已经完成。末位单独表示胜者。比如 12872 要在收到已获取的确认后释放工具资源，才向外返回计时器的结果 2。

[任务程序](../tests/observers/structured.sp)预先安排完成顺序。元组日志记录实际提交的请求，末项为返回值。清理日志在获取应答、提交清理和进入外层续接时记录事件。分别编码为 `2r + 1`、`2r + 2` 和 `0`。回放器只解码事件，不排序、不去重。模型没有覆盖任意调度器、违约驱动或进程中断。

负向核验在临时模块中分别插入未到达的请求、重复首项、颠倒嵌套释放、漏记已承诺的释放、为未完成获取添加释放，以及改动一个编码字节。另将 125 换成 152、15 换成 1，改动闭包返回值，并把返回任务时的空日志从 0 换成 2。此前十次检查均因等式两端不一致而失败。此次还分别把 1271 的胜者改为 2、把 12872 的释放事件删掉、把 A 的第二条消息从 3 改为 2。这三处篡改都被 Agda 的等式检查拒绝。

## 运行符合性适配器

[适配器](../tests/rust_observer.py)保留源文件和文法散列，按[试验实现目录](../tests/observers/spore-next.toml)判定。下面的二次复核使用所选规范工作区的文法与案例，同时显式传入这个实现目录。直接调用默认 `spore-conform check` 会去规范的正式目录查找尚未登记的原型。

```sh
result="$PWD/.artifacts/result.json"
catalog="$PWD/tests/observers"
uv run --frozen python tests/rust_observer.py --observer "$observer" \
  --revision "$revision" --spec "$design/spec" --output "$result"
(cd "$design" && uv run --project "$design" --frozen python - "$result" "$catalog" <<'PY'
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
)
```

上述检查均不向规范登记观察。106 组具体程序回放和按案例判断的符合性结果有不同的计数单位。两者都不能推出 Rust 编译器对任意源码的保型性。
