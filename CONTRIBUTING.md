# 贡献指南

修改前先读[规范入口](spec/README.md)，确定改动属于语言规则、案例还是实现接入协议。提案与设计历史由 spore-evolution 保存，编辑器与高亮资产由 Hypha 维护。

## 准备 checkout

本地开发和 CI 使用 [mise.toml](mise.toml) 指定的 Node.js 主版本。另需 Python 3.12 或更高版本、uv、npm 和 mise。在仓库根目录运行以下命令。

```bash
mise install
mise run setup
```

`syntax/` 使用 `package-lock.json` 锁定依赖。`mise run setup` 安装锁定的 Python 与 Node 依赖并配置 Git hooks；完整验证使用：

```bash
mise run test
mise run check
```

`mise run test` 与 CI 运行 CST／运算符测试、pytest、`spore-spec check` 和 `spore-conform check`。`mise run check` 校验 mise 任务定义并运行只读 prek hooks（Ruff、ty、deptry、Import Linter、Tombi、Oxlint、Oxfmt、Knip、rumdl、Vale、Lychee、typos、ast-grep、Semgrep、jactionlint、zizmor、Gitleaks）；格式修正显式执行 `mise run format`。

## 修改规范与案例

1. 找到[规则登记表](spec/rules.toml)中对应的规则 ID，以及语法、语义或符合性正文。调整规则时同步修改正文与相应案例；规则 ID 不跟随章节标题或路径变化。
2. [案例目录](spec/conformance/cases/)按管线停层组织：`syntax/{reject,accept,structure}`、`static/{reject,accept}`、`dynamic/{fail,ok}`。一个案例是一份程序和它的停层，源码与 toml 同目录。格式见[接入协议](spec/conformance/protocol.md)。
3. `syntax/accept` 的源码必须有同名 CST 金树，`syntax/reject` 必须被文法拒绝，`syntax/structure` 用同构或异构对约束结构解释。其余案例的源码必须通过语法识别。
4. `spec/guide.md` 中标为 spore 的代码块是完整模块，由 `spore-spec check` 和 pytest 检查；概念片段使用 text。导览的演算 JSON 与命令由相邻 Lab 的 `just guide-check` 对照真实共享案例执行。
5. 完整设计示例维护在相邻 Lab 的 `examples/`，由 Lab 的 `just examples-check` 或本仓库的 `uv run --frozen spore-spec check --examples ../spore-lab/examples` 检查。示例只作为语法门禁与设计目标。修改示例不能替代规范规则或符合性案例，证明和语义进度须有实现观察支持。

单独检查文法和 CST：

```bash
npm test --prefix syntax
node syntax/cst.mjs spec/conformance/cases/dynamic/ok/inc-int.sp
node syntax/cst.mjs spec/conformance/cases/dynamic/ok/inc-int.sp --shape
uv run --frozen spore-spec check
```

脚本默认加载 `spec/grammar/spore.ohm`，与工作目录无关；`-f` 可指定文法，`-g` 指定文法名。Python 桥接器通过 `NODE_BIN` 覆盖默认的 `node`。

文法有意改变 CST 时，用以下命令更新接受案例的金树，并逐项审阅差异：

```bash
uv run --frozen spore-spec check --write
uv run --frozen spore-spec check
```

只迁移目录时，案例 ID、预期、内容哈希、文法与金树均应保持一致。文法哈希只取 `.ohm` 文件内容；源码哈希算法见接入协议。

## 修改套件与质量验证

`syntax/cst.mjs` 导出的 `createParser(grammarSource)` 编译一次文法。对每份源码调用 `match(source, "Module")`。成功后可从同一次匹配取得原始金树 `cst()`、运算符消解后的 `shape()`，或带半开 UTF-8 字节区间的 `sourceTree({ maxNodes, maxDepth })`。失败结果携带 `diagnostic`。Proof 用带区间的树展开声明并重检证书。解析器提供实际引擎版本和文法 SHA-256。

带来源修饰符的签名在 CST 中按 `fn` 或 `static` 分支，保留 `SourceModifier`。供 Proof 使用的 v1 `sourceTree()` 按语义来源投影为 `AxiomDecl` 或 `PrimitiveDecl`，各自保留值／函数签名和源码区间。

Python 套件使用同一工具的 `--batch`。标准输入为 `{"version":1,"inputs":[{"source":"type T;","mode":"recognize"}]}`，也可用 `path` 指定源码文件。`results` 按输入顺序返回每份源码的 `accepted`、`message` 和 `tree`。`recognize` 跳过树投影，`cst` 和 `shape` 分别用于金树与结构对。语法拒绝是一项结果，工具故障使整个批次失败。

`match.headers()` 从带区间的源码树检查本地声明头。批量模式 `headers` 的 `accepted` 仍指语法识别结果，识别成功后从 `tree.status` 和 `tree.diagnostics` 读取声明头结论。修改 `where` 判断时，为相应静态案例登记 `S-where`，并用 `spore-spec check-headers FILE` 核对预期的诊断。检查边界见[套件指南](spec/conformance/README.md#声明头检查)。

[条件展开](syntax/conditions.mjs)给出 [S-if](spec/semantics.md#s-if) 的可执行示例。`lowerConditional(node, facts)` 接受同一次 `sourceTree()` 投影中的 `if` 节点和以表达式节点为键的 Map。裸主语须给出已展开别名、实例化后的静态类型 `type`。只有类型和分支声明提供默认规则，精化不会继承基础类型的规则。规则的计算还须给出已核验的 `pure`、`total`，委托时同时给出结果类型。它构造普通绑定和匹配树，保留原始名字引用与失败分支的作用域。测试显式供应这些前提，不据此推断任意程序的纯性、终止性或求值结果。用 `node --test syntax/conditions.test.mjs` 单独检查。

默认规则和 `when` 模式中的构造头若含有调用或泛型应用，也须为整个头表达式给出 `pure` 和 `total`。例如 `List[Int].Item { ... }` 的判断挂在 `List[Int].Item` 上。直接引用的名字和限定名（如 `Bool.True`）无需额外判断。

[默认解释](syntax/interpretations.mjs)使用同一份 `sourceTree()` 上的判断。`interpretations(owner, facts)` 读取类型或分支直接声明的规则，要求每个定义体已有 `pure` 和 `total` 判断。`lowerInterpretation(subject, demand, facts)` 的 demand 可以是 `"type"`、`"function"`、具体类型对象或表示无目标的 `undefined`。接收者的判断提供静态类型 `type`（实例通过 `declaration` 指向声明）、从规则节点到该次实例化后目标类型的 `targets` 映射和可选的已核验子类型转换项 `coercion`。定义相等的类型共用对象。运行 `node --test syntax/interpretations.test.mjs` 可检查单步选择和绑定；类型归约、依赖代入及全定义性证明由调用方提供。

`lowerRefinement(node, facts)` 接受带 `Refinement` 的表达式，要求原主语也具备 `pure` 和 `total`。若基础类型表达式的 `denotes` 已给出，则保留其展开别名后的类型身份。它与 `if` 条件共用展开，成功和失败分支分别引用标准库的 `Unit` 与 `Empty`。`lowerPattern(pattern, facts)` 可单独用于普通匹配。要观察精化值，给具体子模式提供规范化的期望类型 `expected`，精化层以 `{ kind: "Refined", base }` 表示，记录模式另给已经解析的构造头类型 `head`。同一类型实例使用同一对象。例子见[条件测试](syntax/conditions.test.mjs)。这些接口演示给定判断后的展开，完整的分支证据推导仍须由类型检查器实现。

`lowerRefinementGap(pattern, facts)` 展示[精化覆盖](spec/semantics.md#s-refinement-coverage)的最后一步。调用方提供未覆盖的基础模式、该位置的精化类型 `expected` 和在该分支上下文中归约过的 `validType`。只有标准库 `Empty` 可以触发空消去。接口不负责枚举缺口或计算类型的正规形。

Python 的 `catalog` 加载规则和案例，`syntax` 组织语法与声明头检查，`conformance` 判定与保存实现观察。CLI 组织参数和报告。Node CST 桥接器与声明头检查器位于 `syntax/`，自定义静态分析与变异测试配置位于 `.config/`。

工具行为改动应有对应的回归测试，尤其是观察判定和进度写入；测试应检查结果与文件状态。文档导航使用离线链接检查，避免用测试固定标题措辞或章节顺序。

日常拓展验证通过 `mise run coverage`（Python 分支覆盖率与 Node 覆盖率）和 `mise run benchmark`（结构判定基准）运行。慢速或按需实验命令：

```sh
# 变异测试（Python verdict + Ohm CST parse）
uv run --frozen --group quality mutmut run 'spore_spec.conformance.verdict.x__structure*' 'spore_spec.conformance.verdict.x__token*'
npm run mutate --prefix syntax

# 在线校验 GitHub Actions
uvx --with shellcheck-py==0.11.0.1 --with ruff==0.16.9 jactionlint==2.3.0 --online=strict --strict-exit --shellcheck=shellcheck --ruff=ruff

# 依赖漏洞审计（需 PATH 装有 osv-scanner）
mkdir -p .artifacts/quality
osv-scanner scan source --lockfile=uv.lock --lockfile=syntax/package-lock.json --format=json --output-file=.artifacts/quality/osv.json
```

## 审阅与提交

PR 标题使用英文并遵循仓库标题规范，正文采用[仓库模板](.github/pull_request_template.md)。区分结构迁移与行为变更，说明验证范围；绿色检查不替代语义或证明验证。实现观察的提交与矛盾分诊见[符合性套件指南](spec/conformance/README.md)。
