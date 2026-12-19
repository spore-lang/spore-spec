# Spore Spec

本仓库定义 Spore 的具体语法、静态与动态语义、形式化证明与符合性要求，并维护对应的案例套件与实现中立的检查工具（`spore-spec` 与 `spore-conform`）。主要读者是语言实现者与规范维护者。

本仓库专注语言标准本身与校验工具，不绑定特定编译器实现、运行时或标准库分发仓。

## 从哪里开始

| 任务 | 入口 |
| --- | --- |
| 从零读懂语言与核心演算 | [语言与演算导览](spec/guide.md) |
| 快速理解关键语法及分类 | [语法速览](spec/quick-reference.md) |
| 阅读语言定义，确认规则的权威与覆盖范围 | [规范入口](spec/README.md) |
| 查看语法预设运算符与重载表 | [文法预设](spec/grammar/prelude.sp) |
| 让任意实现运行案例并提交观察 | [符合性套件](spec/conformance/README.md)与[接入协议](spec/conformance/protocol.md) |
| 复查核心演算、纯度、任务清理与擦除的证明 | [Agda 证明与验证边界](proofs/README.md) |
| 修改规范、维护案例或检查工具 | [贡献指南](CONTRIBUTING.md) |

## 在本地运行检查

在仓库根目录使用 Python 3.12+、uv、mise 和随 Node.js 提供的 npm 运行以下命令。工具从同一份 checkout 读取文法、预设记号表与符合性案例。

```bash
mise install
mise run setup
mise run test
mise run check
```

`mise run test` 校验文法、CST 金树、声明头检查、案例套件、实现观察及 Agda 证明；`mise run check` 运行只读静态检查门禁。实现观察的格式与提交方式见[符合性套件指南](spec/conformance/README.md)。
