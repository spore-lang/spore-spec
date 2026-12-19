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

`mise run test` 与 CI 运行 CST／运算符测试、pytest、`spore-spec check`、`spore-conform check` 和 [Agda 证明](proofs/README.md)。单独运行 `mise run test:proofs` 时，mise 会按任务配置准备 Agda。

`mise run check` 校验 mise 任务定义并运行只读 prek hooks（Ruff、ty、deptry、Import Linter、Tombi、Oxlint、Oxfmt、Knip、rumdl、Vale、Lychee、typos、ast-grep、Semgrep、jactionlint、zizmor、Gitleaks）；格式修正显式执行 `mise run format`。

## 标准库文档

维护标准库公开接口时，在同一份 `.sp` 源码里用英文写[声明说明与示例](spec/stdlib/README.md#示例与反例)。用 `uv run --frozen spore-spec check` 检查文档，再[查阅生成结果](README.md#查阅标准库)。只在已经确定版本或迁移路径时添加 `@since` 或 `@deprecated`。生成物留在本地。

命令行和离线手册共用 `uv run --frozen spore-spec docs --format json` 导出的索引。指定名称时 JSON 只包含选中的条目及其示例。版本 1 包含以下字段。

| 字段 | 读法 |
| --- | --- |
| `version` | 索引格式版本，当前为整数 `1` |
| `entries` | 按完整限定名索引模块与公开声明。`file` 相对仓库根目录，`line` 从 1 起算，`[start, end)` 以 UTF-8 字节计。为保持版本 1 的索引格式，保留字段 `target` 固定为 `null` |
| `examples` | 以条目中引用的案例或绑定为键。`source` 给出完整程序，`snippet` 定位选中的绑定，`stop`、`type` 和 `value` 表示预期，`verified_by` 列出在目标层通过判定的实现版本 |

### 翻译与读者接口

维护译文时按[标准库译文](spec/stdlib/translations.md)提取材料、对照接口变化和检查覆盖。原文、分组、示例和发布状态各有自己的维护位置。

`docs -f json` 始终输出上述原文索引。显式加 `-l` 选择版本 2，例见 `uv run --frozen spore-spec docs builtin.symm -f json -l zh-Hans`。`package`、`snapshot` 和 `source_language` 标识当前原文索引，`requested` 记录偏好。每条声明保留原文 `docstring`，另有 `localized`、`resolved_language`、`selection` 和 `skipped`。`based_on` 是复核依据，`revision` 标识所选文字。展示端应使用同一条选择结果，缓存需区分快照、偏好、界面语言及各所选译本的修订。

## 修改规范与案例

1. 先按[阅读顺序与权威](spec/README.md#阅读顺序与权威)找到负责该要求的正文。导览用完整程序解释用法，速览列常用拼写，两者都引用对应规则。
2. 按[规则登记表](spec/rules.toml)的 ID 同步修改正文和相应案例。移动章节时保留规则 ID。
3. [案例目录](spec/conformance/cases/)按管线停层组织：`syntax/{reject,accept,structure}`、`static/{reject,accept}`、`dynamic/ok`。一个案例是一份程序和它的停层，源码与 toml 同目录。格式见[接入协议](spec/conformance/protocol.md)。
4. `syntax/accept` 的源码必须有同名 CST 金树，`syntax/reject` 必须被文法拒绝，`syntax/structure` 用同构或异构对约束结构解释。其余案例的源码必须通过语法识别。
5. `spec/guide.md` 中标为 spore 的代码块是完整模块，由 `spore-spec check` 和 pytest 检查；概念片段使用 text。导览的演算 JSON 与命令由相邻 Lab 的 `just guide-check` 对照真实共享案例执行。
6. 完整设计示例维护在相邻 Lab 的 `examples/`，由 Lab 的 `just examples-check` 或本仓库的 `uv run --frozen spore-spec check --examples ../spore-lab/examples` 检查。示例只作为语法门禁与设计目标。修改示例不能替代规范规则或符合性案例，证明和语义进度须有实现观察支持。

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

修改语法桥接器时，输入、返回值与调用前提见[桥接器接口](syntax/README.md)。修改 `where` 判断或类型项的宇宙约束时，为相应静态案例登记 `S-where` 或 `S-type-item-membership`，再用 `spore-spec check-headers FILE` 核对诊断。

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
