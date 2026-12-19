---
name: spore-spec-audit
description: 对 spore-spec 仓库进行全仓非形式化质量与一致性审查，覆盖语言规范设计冲突、符合性案例与双栈单测冗余、检查与验证门禁盲区、以及工程架构与文档漂移。用于全仓体检、规则/案例/工具链一致性审计或清理前摸底；不覆盖 Agda 形式化证明正确性验证、常规功能实现或纯格式整理。
---

# Spore Spec 全仓审查

产出有证据、可决策的仓库审计结论，默认只读且不修改受跟踪源码或金树；仅在用户明确要求修复时才在授权范围内改动。

## 建立基线与边界

开工前固定当前分支、commit、工作区脏状态与审查范围。本流程默认排除 `proofs/` 下 Agda 证明本身的正确性审查，但仍需检查规范正文对 `proof-goals.md` 等边界声明的引用是否一致。

先按权威层级阅读入口文档，确立契约而非凭印象臆断：

- 权威范围与规则状态：[规范入口](../../../spec/README.md) 与 [规则登记表](../../../spec/rules.toml)
- 套件约定与校验命令：[贡献指南](../../../CONTRIBUTING.md) 与 [mise.toml](../../../mise.toml)
- 案例格式与接入边界：[符合性套件指南](../../../spec/conformance/README.md) 与 [接入协议](../../../spec/conformance/protocol.md)

基线检查一律通过 `mise run` 执行，禁止只跑裸 `uv run pytest`（`syntax/node_modules` 未装配时 Python↔Node 桥接会批量误报 `ohm-js not found`）。使用非写入命令（禁止 `spore-spec check --write` 或 `mise run format`）：运行 `mise run test:syntax`、`mise run test:spec`、`mise run test:python`、`mise run check` 及覆盖率命令，记录实际执行的命令、通过/失败结果、耗时异常项与未运行项。

## 维度一：语言设计一致性与完备性

沿权威表逐层交叉核对，重点排查大重构后遗留的语义/语法漂移与“共享文法规则过宽”问题：

- **文法与正文对齐（须用实测探针验证）**：对照 [spore.ohm](../../../spec/grammar/spore.ohm) 与 [syntax.md](../../../spec/syntax.md)，用脚本比对 `keyword`、`reservedOp` 等词法集合与正文枚举，并对 `VisibleDecl<ContainerDecl>`、`BlockItem`、`GenericParams`、`ModifiedDecl` 等复用规则做定向 Ohm 探针，检查是否误放行非法修饰（如 `pub`/`@doc` 附着在 `cases`/运算符/归属断言上、块内 `pub`、`MembershipDecl` 带 `erased`、`axiom` 带 `~>` 等）。同时对非 `guide.md` 的所有 `spec/**/*.md` 内 `spore` 代码块做语法解析核验。
- **规则登记表与正文对齐**：双向核对 [rules.toml](../../../spec/rules.toml) 与 `spec/**/*.md` 标题，检查 `checked`/`documented` 状态是否与 [semantics.md](../../../spec/semantics.md)「覆盖范围」及仓库本地检查器范围一致。
- **标准库与跨文档权威对齐**：核对 [spec/README.md](../../../spec/README.md)、[semantics.md](../../../spec/semantics.md)、[spec/stdlib](../../../spec/stdlib/README.md) 下的 `.md`/`.sp`/`docs.toml` 在模块清单（如 `builtin`/`os`/`task`）、外部供应契约（如 `task.run`、`os.encode_utf8` 的信任归属）与旧范式术语残留（如已移除的代数作用/效果措辞）上是否一致。质疑 `.sp` 定义的代数或层级逻辑前，先按 `S-universe` 泛化规则和构造子归纳手工推演反驳。
- **悬决问题与设计文档闭环**：同步比对 [open-questions.md](../../../spec/open-questions.md)、[proof-goals.md](../../../spec/proof-goals.md) 与 [proofs/DesignReview.md](../../../proofs/DesignReview.md)（后者虽在 `proofs/` 下，但记录了导入边界、平台信任与 D1–D4 等核心语言取舍，容易与 `semantics.md` 漂移）。

区分“明确冲突（正文自相矛盾或与文法/标准库不符）”与“待维护者拍板的设计取舍”，后者不得包装为代码 bug。

## 维度二：案例与单测的冗余和盲区

结合脚本统计与抽样精读，同时审视 [spec/conformance/cases](../../../spec/conformance/cases/)、[tests/](../../../tests/)（Python）和 [syntax/](../../../syntax/)（Node）：

- **全目录正确盘点**：注意 `syntax/accept`（`.sp` + `.cst.json`）与 `syntax/reject`（仅 `.sp`）没有 `.toml` 清单，且 `syntax/structure/*.toml` 存在 `left`/`right` 与 `sources = [...]` 两种格式；统计重复与孤立文件时必须覆盖全部 `.sp` 并兼容两种结构字段，避免漏扫或误报孤立。
- **规则覆盖与断言深度**：统计每条 `rules.toml` 规则的停层分布，重点排查：(a) `syntax/structure` 缺少 `rules` 字段及 `syntax/{accept,reject}` 零规则归属导致 `G-*` 覆盖统计失真；(b) `static/accept` 中缺少 `[[binding]]` 类型断言的比例；(c) 仅有单向（纯 reject 或纯 accept）覆盖的规则（注意 `S-implicit-parameter` 仅发警告不拒绝，0 reject 属设计预期，不可误报）；(d) `D-*` 规则是否仅覆盖纯组合子而漏测运行时驱动/取消/竞争路径。
- **案例冗余与机器不可读上下文**：检测去除注释与空白后完全重复的 `.sp` 与 `.toml` 组合、`syntax/structure` 跨对重复的 `.sp`、`old-*`/`retired-*` 历史语法残留、`.cst.json` 金树体量膨胀，以及把包/模块编译上下文仅写在 `#` 注释里、导致协议层无法区分的案例（如 `primitive-*` 系列）。
- **双栈测试重叠与性能浪费**：核查 `test:python`（如 `tests/test_cases.py`）与 `test:spec`（`spore-spec check`）的全仓重复跑批、`syntax/cst.test.mjs` 与 `cases/syntax/` 的逐字重复、单测中逐条启动冷 Node 子进程（`parse_file` 循环）或反复调用 `parse(..., grammar)` 重编译 Ohm 文法（而非共享 `createParser`）造成的耗时膨胀，以及非测试工具脚本（如 `tests/replay_rust.py`、`tests/rust_observer.py`）滞留 `tests/` 带来的门禁盲区。

提出删减或合并案例前，必须核实不会丢失独立的规则 ID、文法分支、CST 结构约束或边界回归价值。

## 维度三：验证与检查机制完备性

核心原则：**解析通过、schema 合法或门禁全绿不等于核心语义与输入边界已被有效验证**。逐层追踪每条检查链路真正验证了什么、又静默放过了什么：

- **主校验链与过滤盲区**：拆解 [cli/spec.py](../../../src/spore_spec/cli/spec.py)、[syntax.py](../../../src/spore_spec/syntax.py) 与 [catalog.py](../../../src/spore_spec/catalog.py)：
  - 核对 `run_spec_check` 的 `headers` 规则白名单与 `headers.mjs` 实际能力及 [conformance/README.md](../../../spec/conformance/README.md) 承诺的覆盖范围（实测对未纳入的 `static/reject`、`static/accept`、`dynamic/ok` 与 `stdlib/*.sp` 跑 `headers` 批处理）。
  - 核查 `catalog.py` 对 `requirement` 枚举、`[[binding]]` 与 `.sp` 顶层绑定存在性（可对照 `cst.mjs` 的 `bindings` 模式）、`rules` 非空与去重、`static/reject` 非法 `binding`、`sources` 类型以及 `consistency` 字段的校验缺口。
  - 注意 `spore-spec check` 放行 `missing`/`outdated` 译文并由 `docs --strict` 单独把关是 [translations.md](../../../spec/stdlib/translations.md) 明确规定的设计，不可误报为缺陷；但仍需实跑 `docs -f report` 确认当前译文覆盖现状。
- **符合性判定与证据记录漏洞**：精读 [verdict.py](../../../src/spore_spec/conformance/verdict.py)、[evidence.py](../../../src/spore_spec/conformance/evidence.py) 与 [progress.py](../../../src/spore_spec/conformance/progress.py)，用反例输入直接验证：跨层观察（如向 `syntax/*` 提交 `static` 或向 `syntax/structure` 提交 `dynamic`）、非法 `status` 字符串、`syntax` 层 `observed.accepted` 与 `status` 不一致、多绑定案例缺失或错填 `binding` 名、`record_observation` 序列化丢失 `claim.binding`/`claim.kind` 或误把同案兄弟绑定标为 `stale`，以及外部 JSON 路径字段（`checker.name`/`case_id`/`layer`）的信任边界。
- **孤立检查器与门禁退化**：核查 [syntax/](../../../syntax/) 中各模块是否真正接入 `cst.mjs`/`headers.mjs`（警惕 [knip.json](../../../syntax/knip.json) 将 `*.test.mjs` 设为入口导致纯测试玩具模块免于检出）；核对 [prek.toml](../../../prek.toml)、[.github/workflows](../../../.github/workflows/)、[.config](../../../.config/) 与 [pyproject.toml](../../../pyproject.toml) 中的动作版本一致率、覆盖率是否设阈值、`stryker.config.mjs` 动态行区间切片是否因重构塌缩、`mutmut`/`import-linter`/`ast-grep`/`vale` 作用域是否过窄，以及 `spore-conform check` 是否因 `evidence/` 为空而长期收集 0 项。

## 维度四：工程架构、文档同步与仓库卫生

- **代码结构与跨语言边界**：用复杂度工具（如 `uv run --frozen --group quality radon cc -s -a src/spore_spec`）与模块规模统计识别高复杂度热点函数（如 `read_reference`、`inspect_cases`、`cli/spec.py:docs`、`syntax/headers.mjs`）；核查 Python ↔ Node 桥接（[ohm.py](../../../src/spore_spec/ohm.py)、[cst.mjs](../../../syntax/cst.mjs)）的错误边界与隐含路径假设（如 `paths[0].parent` 遇嵌套 stdlib 目录时的脆弱性）。
- **协议与生态闭环**：核对 [protocol.md](../../../spec/conformance/protocol.md) 与 `spore-conform list --json` 是否完整机器可读（排查只能靠 prose 约定并在适配器如 `tests/rust_observer.py` 中按案例 ID 硬编码的上下文，如 `primitive-*`），以及 `evidence/`、`implementations/`、`progress/` 长期为空对回归验证的影响。
- **打包完整性与文档同步**：用临时目录执行 `uv build --out-dir <tmp>` 校验 wheel/sdist 内容是否与 [paths.py](../../../src/spore_spec/paths.py) 的资源定位一致（避免非 editable 安装即崩溃且不污染 `dist/`）；核查 [README.md](../../../README.md)、[CONTRIBUTING.md](../../../CONTRIBUTING.md)、[spec/README.md](../../../spec/README.md)、[guide.md](../../../spec/guide.md)、[quick-reference.md](../../../spec/quick-reference.md) 与 `zh-Hans` 译文同步状态。
- **仓库卫生与 Git 边界**：区分受跟踪膨胀（如 `syntax/accept/*.cst.json` 总体积与单文件峰值）与本地残留产物（已删模块遗留的 `.pyc`、体量过大的 `.agents/` 工作树缓存、`mutants/`、`.artifacts/`）；检查 `.gitignore` 规则（如整目录忽略 `.agents/` 会导致仓库级 `.agents/skills/` 无法入库）。

## 核实与交付

每条发现报告前须尝试反驳（核查上游校验、已有单测与明确设计文档），区分“明确缺陷”“设计取舍/待拍板”“验证盲区”和“低风险清理”；合并同类模式而非逐条刷屏，给出精确 `file:line` 或可复现命令/脚本输出证据。

按严重程度（`P0` 阻断性冲突/失效门禁、`P1` 高影响缺陷、静默放行漏洞或显著盲区、`P2` 中等维护成本、设计/文档漂移或中度冗余、`P3` 低风险清理）分组输出，并在结尾附：审查基线（分支/commit/脏状态）、实际执行检查与结果、误报排除记录，以及未覆盖边界（含默认跳过的 Agda 证明边界）。

当四个维度均有充分证据支撑、高优先级发现均已核实且修复方向可验证时停止；不要为了凑数量臆造发现或把个人风格偏好包装为缺陷。
