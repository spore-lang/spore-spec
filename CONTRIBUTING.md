# 贡献指南

本仓库只维护语言标准、形式化证明、符合性案例及实现中立检查工具。权威范围见 [README.md](README.md)（[中文入口](README.zh-CN.md)）。

## 验证命令

```bash
mise install
mise run setup      # 安装锁定依赖与 Git hooks
mise run test       # syntax + pytest + spore-spec/spore-conform + Agda 证明
mise run check      # 只读 prek 静态门禁与 mise 任务校验
mise run format     # 显式修正 Python / TOML / Node 格式
```

单独调试文法或 CST：

```bash
npm test --prefix syntax
node syntax/cst.mjs spec/conformance/cases/dynamic/ok/inc-int.sp --shape
uv run --frozen spore-spec check [--write] [--examples <EXAMPLES_DIR>]
```

脚本默认加载 `spec/grammar/spore.ohm` 与 `spec/grammar/prelude.sp`；Python 桥接器可通过 `NODE_BIN` 覆盖 `node`。

## 修改规范与案例

1. 按[权威表](README.zh-CN.md#规范入口与权威范围)修改负责对应规则的文件，移动章节时保留规则 ID。
2. 同步维护 [spec/rules.toml](spec/rules.toml) 与 [spec/conformance/cases/](spec/conformance/README.md#案例与数据格式)。新增或修改规则时同时更新其 `summary`（一句规范摘要）与 `doc`（正文锚点），核心模块签名变更同步 [spec/contracts/](spec/contracts/)。`syntax/accept` 变更需审阅 `.cst.json` 金树差异。
3. 协议变更同步更新 [spec/conformance/schema/](spec/conformance/schema/) 与对应工具测试。
4. PR 标题遵循 ZenDev 规范，正文使用[仓库模板](.github/pull_request_template.md)；区分结构整理与语义变更。

## 进阶检查

- `mise run coverage` / `mise run benchmark`：覆盖率与结构判定基准。
- `uv run --frozen --group quality mutmut run ...` / `npm run mutate --prefix syntax`：变异测试。
- [静态检查工作流](.github/workflows/ci-static-checks.yml)通过官方 [jdx/arbitre](https://github.com/jdx/arbitre) Action 严格校验 GitHub Actions 工作流和引用的远程操作。本地可用 `arbitre --no-online --strict-exit` 离线检查。
- 编程助手协作规范与仓内全仓审计流程见 [AGENTS.md](AGENTS.md) 及 [spore-spec-audit](.agents/skills/spore-spec-audit/SKILL.md)。
