# Spore Spec

本仓库定义 Spore 的具体语法、语义与符合性要求，并维护对应的案例和验证工具。主要读者是语言实现者与规范维护者。

## 从哪里开始

| 任务 | 入口 |
| --- | --- |
| 从零读懂并试用语言与演算 | [语言与演算导览](spec/guide.md) |
| 快速理解关键语法及分类 | [语法速览](spec/quick-reference.md) |
| 阅读语言定义，确认规则的权威与覆盖范围 | [规范入口](spec/README.md) |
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

`spec/` 保存语言定义、形式文法、标准库规约与符合性套件（`spec/conformance/`）；完整设计示例由相邻 Lab 的 `examples/` 保存。`src/` 与 `syntax/` 实现验证套件与 Ohm CST 桥接器，`tests/` 验证套件自身，`.config/` 存放自定义静态分析与门禁配置。

## 使用工具

工具与规范从同一份 checkout 运行，需要 Python 3.12 或更高版本、uv、[mise 配置](mise.toml)指定的 Node.js、npm 和 mise。在仓库根目录运行以下命令。

```bash
mise install
mise run test
```

`mise run test` 按依赖自动安装锁定的 Python 与 Node 包，并并行运行 Python 测试、CST／运算符测试、语法套件和证据检查。日常使用：

```bash
uv run --frozen spore-spec check
uv run --frozen spore-spec check-headers spec/conformance/cases/static/accept/where-parameter-and-type.sp
uv run --frozen spore-conform list --json
uv run --frozen spore-conform check
```

外部实现应检出明确的规范版本，再按[接入指南](spec/conformance/README.md)运行这些命令。Python 包本身不携带独立运行所需的规范、案例和 Node 资源。

## 当前验证边界

`spore-spec check` 检查语法接受与拒绝、CST 金树、结构对和导览中的完整模块，并对标记 [S-where](spec/semantics.md#s-where) 的静态案例单独核验声明头。`spore-spec check-headers FILE` 可直接检查单个文件。检查范围和退出码见[套件指南](spec/conformance/README.md#声明头检查)。

`uv run --frozen spore-spec check --examples ../spore-lab/examples` 只检查外部示例的语法。静态与动态语义由正文规定，套件对照实现提供的类型、值和失败观察。

证据与实现进度目前尚未录入。检查通过表示仓库内部检查通过，不表示已有实现符合完整规范，也不表示示例中的证明已经验证。

结构维度的当前设计、边界作用域和多维应用统一见[维度规范](spec/dimensions.md)；可识别语法与待实现的静态／计算规则分别标注。
