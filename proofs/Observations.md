# 复核 Rust 观察

本页说明如何把 Rust 实现的黑盒观察接入 Agda 回放与[符合性协议](../spec/conformance/protocol.md)。两者都只向编译器发送 Spore 源码、所需阶段、包上下文与绑定名，不发送案例名、预期判断或参考结果。整个过程不写入 `spec/conformance`。

## 准备观察器

在实现仓库构建支持 JSON 协议的观察器二进制（例如 `observe_next`），并固定提交号：

```sh
rust=../spore
revision=$(git -C "$rust" rev-parse HEAD)
mkdir -p .artifacts
cargo build --locked --manifest-path "$rust/Cargo.toml" -p sporec-driver \
  --example observe_next --target-dir "$PWD/.artifacts/rust"
observer="$PWD/.artifacts/rust/debug/examples/observe_next"
```

注意：早期针对代数作用草案的原型提交（`spore #171`）尚未迁移到当前 `main` 的 `Purity` 与 `task` 规范。面向当前 `main` 执行完整回放与符合性检查前，需先使用已实现 `Purity`、`Ref` 与 `task` 模块的观察器版本。

## 用 Agda 复核实际结果

```sh
mise exec github:agda/agda@2.9.0 -- uv run --frozen python \
  tests/replay_rust.py --observer "$observer"
```

[回放器](../tests/replay_rust.py)向观察器发送源码，读取实际整数对或自然数结果，逐个按严格正则校验格式后才生成临时 Agda 模块。程序文本和原始诊断无法进入 Agda 表达式。检查使用 `--safe --without-K --no-libraries --warning=error` 并关闭接口缓存。所有义务均从[回放定理](Replay.agda)构造：

| 组数 | 输入与可观察量 | 核验 |
| --- | --- | --- |
| 72 | 正负被除数、零被除数、正负非零除数 | Rust 给出的商余与任意满足欧几里得规约的结果一致（`Replay.Division`） |
| 4 | 空列表与多步正整数事件流 | `task.Machine.simulate` 的最终状态与纯模型折叠结果一致（`Replay.MachineReplay`） |

即使有限回放全部通过，也没有证明 Rust 编译器将任意源码翻译到了相应的 Agda 推导。

## 运行符合性适配器

[适配器](../tests/rust_observer.py)按协议为原语案例指定所属模块，保留源文件和文法散列，把语法失败、静态类型、未知、超时和执行失败分别交给 `spore-conform` 判定。试验用的[实现选择](../tests/observers/spore-next.toml)只在本地目录生效。

```sh
uv run --frozen python tests/rust_observer.py --observer "$observer" \
  --revision "$revision" --spec spec --output .artifacts/result.json
uv run --frozen spore-conform check .artifacts/result.json
```

不要把包含未分诊分歧的临时观察 JSON 提交到 `record`。
