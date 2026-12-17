# 复核 Rust 观察

本页说明如何从 Rust 编译器取得实际观察，交给 Agda 和[符合性协议](../spec/conformance/protocol.md)分别复核。发送给编译器的内容只有 Spore 源码、所需阶段、包上下文与绑定名。预期判断、参考结果和证明项只出现在观察器之外。

## 核对版本

- Rust [#171](https://github.com/spore-lang/spore/pull/171) 的 [`d9b0420`](https://github.com/spore-lang/spore/commit/d9b04208dd6ad2a626d86fb8853c23e2b783e630) 提供 `Purity`、`Ref`、元组匹配、结构化任务与平台执行器。
- 规范 [#60](https://github.com/spore-lang/spore-spec/pull/60) 的 [`163307c`](https://github.com/spore-lang/spore-spec/commit/163307cf4593c005abff4d161f515430a004e13f) 包含已合入的 #59 和新增的七个案例。1,194 个案例产生 2,209 项判定，其中语法 1,194、静态 795、动态 218、契约 2，均通过。对输出文件另行复核也全部通过。
- 单独对 #59 合入后的 [`c88de72`](https://github.com/spore-lang/spore-spec/commit/c88de729b769407ec37a93dd5936131bbb162015) 核对得到 2,189 项通过、1 项分歧。原 `task-nested` 中的形参 `task: Int` 遮蔽返回类型里的模块名，#60 改为显式导入 `Task`，保留同名形参与原来的接受预期。

本证明分支叠在纯核证明上，规范案例在另一条分支。复现上述数字时分别把 `rust` 和 `design` 指向对应版本的工作区，在证明工作区根目录执行以下命令。

## 准备观察器

```sh
rust=../spore
design=/path/to/spec-at-163307c
revision=$(git -C "$rust" rev-parse HEAD)
mkdir -p .artifacts
cargo build --locked --manifest-path "$rust/Cargo.toml" -p sporec-driver \
  --example observe_next --target-dir "$PWD/.artifacts/rust"
observer="$PWD/.artifacts/rust/debug/examples/observe_next"
```

## 用 Agda 复核实际结果

```sh
mise exec github:agda/agda@2.9.0 -- uv run --frozen python \
  tests/replay_rust.py --observer "$observer"
```

[回放器](../tests/replay_rust.py)只允许通过严格解析的整数、整数对和整数列表进入临时 Agda 模块。标量列表由输入字符串计算，证明名来自固定的回放方案。检查使用 `--safe --without-K --no-libraries --warning=error`，关闭接口缓存。

| 组数 | 输入与可观察量 | 核验 |
| --- | --- | --- |
| 72 | 正、负与零被除数，正负非零除数 | 实际商余与任意满足欧几里得规约的结果一致。[Division](Replay.agda) |
| 10 | 空串、嵌入 NUL、宽度与标量边界、不同重音写法、混合文字 | 整个原始字节序列等于[独立编码函数](Platform/Encoding.agda)的结果。 |
| 4 | 空列表和多步事件流 | 纯状态机的最终状态等于模型折叠的结果。[MachineReplay](Replay.agda) |
| 4 | 直接匹配、换臂、先构造值、带 `await` 的判断 | 提交日志是从首项开始的连续前缀，结果符合有序选择。[TupleReplay](Replay.agda) |
| 4 | 嵌套正常退出、嵌套取消、取消时获取已完成或尚未完成 | 实测日志与[清理转换](Task/Cancellation.agda)逐项相等。已完成的获取有对应释放，外层恢复的时机正确。 |

[任务程序](../tests/observers/structured.sp)预先安排完成顺序。元组日志记录实际提交的请求，末项为返回值。清理日志在获取应答、提交清理和进入外层续接时记录事件。分别编码为 `2r + 1`、`2r + 2` 和 `0`。回放器只解码事件，不排序、不去重。模型没有覆盖任意调度器、违约驱动或进程中断。

负向核验在临时模块中分别插入未到达的请求、重复首项、颠倒嵌套释放、漏记已承诺的释放、为未完成获取添加释放，以及改动一个编码字节。六次检查均因等式两端不一致而失败。

## 运行符合性适配器

[适配器](../tests/rust_observer.py)保留源文件和文法散列，按[试验实现目录](../tests/observers/spore-next.toml)判定。下面的二次复核使用所选规范工作区的文法与案例，同时显式传入这个实现目录。直接调用默认 `spore-conform check` 会去规范的正式目录查找尚未登记的原型。

```sh
result="$PWD/.artifacts/result.json"
catalog="$PWD/tests/observers"
uv run --frozen python tests/rust_observer.py --observer "$observer" \
  --revision "$revision" --spec "$design/spec" --output "$result"
uv run --project "$design" --frozen python - "$result" "$catalog" <<'PY'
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

上述检查均不向规范登记观察。94 组具体程序回放和按案例判断的符合性结果有不同的计数单位。两者都不能推出 Rust 编译器对任意源码的保型性。
