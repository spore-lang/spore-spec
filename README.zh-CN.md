# Spore Spec

[English](README.md) · **简体中文**

这里维护 **Spore 语言标准**、语义模型和符合性套件。`spore-spec` 与 `spore-conform` 是实现中立的检查工具，不依赖特定编译器、运行时或标准库发行版。

程序、规格和证明都用 Spore 写，由 [Spore 编译器](https://github.com/spore-lang/spore)直接检查，无需安装 Agda。本仓库用 [Agda](proofs/README.zh-CN.md) 研究语言本身，例如证明纯核心模型的一致性。

## 规范入口与权威范围

| 来源 | 权威范围 |
| --- | --- |
| [具体语法](spec/syntax.md) | 词法、句法说明与跨实现结构解释 |
| [Ohm 文法](spec/grammar/spore.ohm) | 源码接受与拒绝；文法名 `Spore`，入口 `Module` |
| [文法预设](spec/grammar/prelude.sp) | 预加载重载（`add`/`multiply`/`same`）与理论类型预设运算符结合性 |
| [结构维度](spec/dimensions.md) | 维度表达式、边界绑定与部分应用契约 |
| [Cartesian 合成与 Glue](spec/glue.md) | 内核的局部等价、宇宙合成和类型路径的计算条件 |
| [语义](spec/semantics.md) | 静态合法性（`S-*`）、动态行为（`D-*`）与跨层性质 |
| [规则登记表](spec/rules.toml) | 规则的结构化权威索引：稳定 ID（`G-*`/`S-*`/`D-*`/`C-*`）、所属层、状态（`checked`/`documented`）、单句规范摘要 `summary` 与正文锚点 `doc`；格式见 [rules.schema.json](spec/conformance/schema/rules.schema.json)，`spore-spec check` 校验锚点 |
| [核心契约](spec/contracts/) | `builtin`、`numeric` 与 `task` 模块的签名存根，语义正文引用的核心类型、构造器与函数签名以此为准 |
| [符合性套件](spec/conformance/README.md) | 案例套件、观察比较规则、Schema 与 `spore-conform` 协议 |
| [语义模型与 Agda 证明](proofs/README.zh-CN.md) | 纯核心一致性、纯度隔离、任务清理与立方模型证明 |
| [语法桥接器](syntax/README.md) | Ohm CST 投影、声明头检查与结构/展开预言机 |

发现正文、案例与实现观察不一致时按[分诊流程](spec/conformance/README.md#证据分诊与特殊上下文)处理；`checked` 表示已有案例可核验，`documented` 表示实现可报告 `unknown`。

## 规范版本

规范用 Git 标签标识版本。小版本标签固定在发布时的提交上，大版本标签指向该系列最新发布的小版本。例如，发布 `v0.2` 时，`v0` 改指 `v0.2`，`v0.1` 不动。仅向 `main` 推送提交不会更新标签。

- `v0` 阶段，锁定 `v0.1` 这样的具体小版本，手动升级。
- 从 `v1` 起，小版本仅限兼容的正确性修复。新增功能和破坏性变更都必须升大版本，包括不兼容的修复。跟踪 `v1` 即可自动获取 `v1.1`、`v1.2` 等修复，切换到 `v2` 则需要显式升级。

## 本地检查

需要 Python 3.12+、uv、mise 和 Node.js：

```bash
mise install
mise run setup
mise run test
mise run check
```

修改流程与提交流程见[贡献指南](CONTRIBUTING.md)。
