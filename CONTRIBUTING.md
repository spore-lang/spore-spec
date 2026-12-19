# 贡献指南

修改前先读[规范入口](spec/README.md)，确定改动属于语言规则、文法、形式化证明、案例还是实现接入协议。本仓库只维护语言标准本身及实现中立的检查与符合性工具。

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

## 修改规范与案例

1. 先按[阅读顺序与权威](spec/README.md#阅读顺序与权威)找到负责该要求的正文。导览用完整程序解释用法，速览列常用拼写，两者都引用对应规则。
2. 按[规则登记表](spec/rules.toml)的 ID 同步修改正文和相应案例。移动章节时保留规则 ID。
3. [案例目录](spec/conformance/cases/)按管线停层组织：`syntax/{reject,accept,structure}`、`static/{reject,accept}`、`dynamic/ok`。一个案例是一份程序和它的停层，源码与 toml 同目录。格式见[接入协议](spec/conformance/protocol.md)。
4. `syntax/accept` 的源码必须有同名 CST 金树，`syntax/reject` 必须被文法拒绝，`syntax/structure` 用同构或异构对约束结构解释。其余案例的源码必须通过语法识别。
5. `spec/guide.md` 中标为 `spore` 的代码块是完整模块，由 `spore-spec check` 和 pytest 检查；概念片段使用 `text`。
6. 需要对外部 `.sp` 示例目录做语法识别检查时，可使用 `uv run --frozen spore-spec check --examples <EXAMPLES_DIR>`。外部示例仅作语法门禁，不能替代规范规则或符合性案例。

单独检查文法和 CST：

```bash
npm test --prefix syntax
node syntax/cst.mjs spec/conformance/cases/dynamic/ok/inc-int.sp
node syntax/cst.mjs spec/conformance/cases/dynamic/ok/inc-int.sp --shape
uv run --frozen spore-spec check
```

脚本默认加载 `spec/grammar/spore.ohm` 与 `spec/grammar/prelude.sp`，与工作目录无关；`-f` 可指定文法，`-g` 指定文法名。Python 桥接器通过 `NODE_BIN` 覆盖默认的 `node`。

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
