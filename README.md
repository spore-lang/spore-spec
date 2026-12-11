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
| 修改规范、维护案例或验证工具 | [贡献指南](CONTRIBUTING.md) |

## 仓库分工

| 仓库 | 角色 |
| --- | --- |
| **spore-spec**（本仓库） | 语言规范、符合性案例、观察证据与套件 |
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
