# Spore Spec

本仓库定义 Spore 的具体语法、语义与符合性要求，并维护对应的案例和验证工具。主要读者是语言实现者与规范维护者。

## 从哪里开始

| 任务 | 入口 |
| --- | --- |
| 从零读懂并试用语言与演算 | [语言与演算导览](spec/guide.md) |
| 快速理解关键语法及分类 | [语法速览](spec/quick-reference.md) |
| 阅读语言定义，确认规则的权威与覆盖范围 | [规范入口](spec/README.md) |
| 查找标准库模块及源码 | [标准库规约](spec/stdlib/README.md) |
| 让实现运行案例并提交观察 | [符合性套件](spec/conformance/README.md)与[接入协议](spec/conformance/protocol.md) |
| 复查核心演算、纯度、任务清理与擦除的证明 | [Agda 证明与验证边界](proofs/README.md) |
| 对照 Rust 原型或复现待决问题 | [观察与复核](proofs/Observations.md)与[设计分歧](proofs/DesignReview.md) |
| 修改规范、维护案例或验证工具 | [贡献指南](CONTRIBUTING.md) |

## 查阅标准库

[准备本地环境](CONTRIBUTING.md#准备-checkout)后可直接查询声明，或生成一份带搜索的离线手册。

```bash
uv run --frozen spore-spec docs builtin.Id.inductor
uv run --frozen spore-spec docs builtin.symm -l zh-Hans
uv run --frozen spore-spec docs --format html -o stdlib.html
```

默认显示英文原文。用 `-l zh-Hans` 查阅简体中文，缺失或过期的译文会回退到英文。界面语言可用 `--ui` 单独指定。离线手册可以随时切换语言。

省略名称时列出模块。也可写 `List.inductor` 这样的唯一后缀。查询 `Path` 时，工具会列出立方路径 `builtin.Path` 和文件系统路径 `os.Path` 供选择。离线手册用 `/` 搜索，按回车打开第一项，用标题链接定位声明。工具接入方式见[标准库文档](CONTRIBUTING.md#标准库文档)。

## 仓库分工

| 仓库 | 角色 |
| --- | --- |
| **spore-spec**（本仓库） | 语言规范、规范证明、符合性案例、观察证据与套件 |
| **spore-evolution** | 提案与设计历史（SEP） |
| **spore-lab** | 设计示例、演算、语言工具链与程序归约研究；按明确子集验证实现 |
| **spore** | 语言实现（Rust 编译器 / 解释器） |
| **hypha** | 编辑器体验与语法高亮资产（VS Code 扩展、Lezer / TextMate / Shiki） |

## 在本地运行检查

在仓库根目录使用 Python 3.12+、uv、mise 和随 Node.js 提供的 npm 运行以下命令。工具从同一份 checkout 读取文法、案例和标准库源码。

```bash
mise install
mise run test
```

套件校验案例、CST 金树和已录入的实现观察。各项检查的覆盖范围及观察提交方式见[符合性套件指南](spec/conformance/README.md)。
