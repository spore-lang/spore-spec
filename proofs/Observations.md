# 复核 Rust 观察

本页固定一次实验的输入，分开运行 Agda 回放与[符合性协议](../spec/conformance/protocol.md)。两者都从 Rust 取得观察。回放检查推导，协议检查实现与案例是否一致。整个实验不写入 `spec/conformance`。

## 准备两个 checkout

在本仓库按[贡献指南](../CONTRIBUTING.md#准备-checkout)准备环境。Rust 使用 [spore #171](https://github.com/spore-lang/spore/pull/171) 的 `5ede43e2f7c711b565dd4b178345e82915e561cd`，需要 Rust 1.95。在本仓库根目录执行下列命令，将 `rust` 设为这个提交的独立、干净的工作目录。下文的命令在同一 shell 中执行。若提交核对不一致，先检查工作目录。

```sh
rust=../spore
revision=$(git -C "$rust" rev-parse HEAD)
test "$revision" = 5ede43e2f7c711b565dd4b178345e82915e561cd
mkdir -p .artifacts
cargo build --locked --manifest-path "$rust/Cargo.toml" -p sporec-driver \
  --example observe_next --target-dir "$PWD/.artifacts/rust"
observer="$PWD/.artifacts/rust/debug/examples/observe_next"
```

[观察器](https://github.com/spore-lang/spore/blob/5ede43e2f7c711b565dd4b178345e82915e561cd/crates/sporec-driver/examples/observe_next.rs)接收源码、所需阶段、包上下文与绑定名。比较语法结构时另传第二份源码。案例名、预期判断和参考结果不会发送给编译器。实验使用本地解释器，不启用宿主文件操作。

## 用 Agda 复核实际结果

```sh
mise exec github:agda/agda@2.9.0 -- uv run --frozen python \
  tests/replay_rust.py --observer "$observer"
```

[回放器](../tests/replay_rust.py)生成程序，读取实际整数对或整数列表，逐个验证格式后才生成临时 Agda 模块。程序文本和原始输出无法成为 Agda 表达式。检查使用 `--safe --without-K --no-libraries --warning=error` 并关闭接口缓存。所有义务均从[回放定理](Replay.agda)构造。

| 组数 | 输入与可观察量 | 核验 |
| --- | --- | --- |
| 72 | 正负被除数、零被除数、正负非零除数 | Rust 给出的商余与任意满足欧几里得规约的结果一致 |
| 4 | 同一标签的抽象请求和具体请求 | 两个应答分别来自调用者和局部处理器 |
| 8 | 工厂调用与其返回字段的调用 | 改变第一层来源只改变该层应答 |
| 6 | 显式丢弃、具名未恢复、实际恢复 | 按登记点检查清理次序和执行推导 |
| 6 | 操作臂被外层取消、恢复后再次中止 | 处理器求值与栈步进一致，额外检查多次登记相同编号和擦除参数 |

完成时显示 `Agda verified 96 observations`。即使回放通过，也没有证明 Rust 将任意源码翻译到了相应的 Agda 推导。

## 组合符合性案例

Spec 的主线为 `4c14537`。#53 `4b81f0b` 限制操作签名，#54 `7285056` 引入来源穿透，#55 `38fc5d0` 在 #54 上加入清理。#53 与 #55 的案例改动路径不相交。以下命令只在新的临时目录中装配案例与判定工具，不合并分支或重写规范正文。

若本地没有这些提交，先从本仓库的 GitHub 远端取回对应的分支和主线。请保留下方精确的提交号，避免把新规则误认为实验基线。

```sh
baseline=4c14537561004000ac8371c22c01ebbde98f9edd
small=4b81f0bb1fe6a6ba5a2ef77124097f7b98c1ebd6
tunnel=7285056858254254aa2dc69c8e3544b5e5b9b5f5
cleanup=38fc5d0f2de850de6fe72a0cf1892d88b1a109f0

git merge-base --is-ancestor "$tunnel" "$cleanup"
test "$(git merge-base "$small" "$cleanup")" = "$baseline"
mkdir -p .artifacts
d=$(mktemp -d .artifacts/design.XXXXXX)
git archive "$cleanup" -- src spec/grammar/spore.ohm spec/rules.toml \
  spec/stdlib spec/conformance/cases | tar -xf - -C "$d"
git diff --binary "$baseline" "$small" -- spec/conformance/cases |
  git apply --directory="$d" -
mkdir -p "$d/spec/conformance/implementations"
cp tests/observers/spore-next.toml "$d/spec/conformance/implementations/"
echo "$d"
```

[适配器](../tests/rust_observer.py)为协议要求的几个原语案例指定所属模块，保留源文件和文法散列。它把语法失败、静态拒绝、未知、超时和执行失败分别交给套件判定。试验用的[实现选择](../tests/observers/spore-next.toml)只复制到临时目录。

```sh
uv run --frozen python tests/rust_observer.py --observer "$observer" \
  --revision "$revision" --spec "$d/spec" --output "$d/result.json"
```

随后用快照中的 `spore-conform` 对同一份观察再次独立判定。

```sh
PYTHONPATH="$d/src" .venv/bin/spore-conform check "$d/result.json"
```

在上述版本上，最后两条命令各返回退出码 1。请分别运行并检查报告。1,218 个案例给出 2,259 项判定，按层分别为契约 2 项、语法 1,218 项、静态 818 项、动态 221 项。两项[待分诊的静态分歧](DesignReview.md#正文与案例)涉及 `declared-universe` 和 `refinement-stable-subject`，其余 2,257 项通过。重跑若出现其他差异，应回查输入和实现。不要把带分歧的 JSON 交给 `record`。
