# Spore Spec

这里维护 **Spore 语言标准**、语义模型和符合性套件。`spore-spec` 与 `spore-conform` 是实现中立的检查工具，不依赖特定编译器、运行时或标准库发行版。

程序、规格和证明都用 Spore 写，由 [Spore 编译器](https://github.com/spore-lang/spore)直接检查，无需安装 Agda。本仓库用 [Agda](proofs/README.md) 研究语言本身，例如证明纯核心模型的一致性。

## 规范入口与权威范围

| 来源 | 权威范围 |
| --- | --- |
| [具体语法](spec/syntax.md) | 词法、句法说明与跨实现结构解释 |
| [Ohm 文法](spec/grammar/spore.ohm) | 源码接受与拒绝；文法名 `Spore`，入口 `Module` |
| [文法预设](spec/grammar/prelude.sp) | 预加载重载（`add`/`multiply`/`same`）与预设运算符结合性 |
| [结构维度](spec/dimensions.md) | 维度表达式、边界绑定与部分应用契约 |
| [Cartesian 合成与 Glue](spec/glue.md) | 内核的局部等价、宇宙合成和类型路径的计算条件 |
| [语义](spec/semantics.md) | 静态合法性（`S-*`）、动态行为（`D-*`）与跨层性质 |
| [规则登记表](spec/rules.toml) | 规则的结构化权威索引：稳定 ID（`G-*`/`S-*`/`D-*`/`C-*`）、所属层、状态（`checked`/`documented`）、单句规范摘要 `summary` 与正文锚点 `doc`；格式见 [rules.schema.json](spec/conformance/schema/rules.schema.json)，`spore-spec check` 校验锚点 |
| [核心契约](spec/contracts/) | `builtin` 与 `task` 模块的签名存根，语义正文引用的核心类型、构造器与函数签名以此为准 |
| [符合性套件](spec/conformance/README.md) | 案例套件、观察比较规则、Schema 与 `spore-conform` 协议 |
| [语义模型与 Agda 证明](proofs/README.md) | 纯核心一致性、纯度隔离、任务清理与立方模型证明 |
| [语法桥接器](syntax/README.md) | Ohm CST 投影、声明头检查与结构/展开预言机 |

发现正文、案例与实现观察不一致时按[分诊流程](spec/conformance/README.md#证据分诊与特殊上下文)处理；`checked` 表示已有案例可核验，`documented` 表示实现可报告 `unknown`。

## 本地检查

需要 Python 3.12+、uv、mise 和 Node.js：

```bash
mise install
mise run setup
mise run test
mise run check
```

修改流程与提交流程见[贡献指南](CONTRIBUTING.md)。
