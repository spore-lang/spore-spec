# Spore Spec 协作指南

本仓库只维护 **Spore 语言规范**、Ohm 文法与预设、符合性套件、实现中立检查工具及 Agda 形式化模型；编译器、标准库与观察器归属 `spore` 仓库。发现规范与实现不一致时先排查根因，不为了迎合实现捷径而削弱规则或案例期望。

优先在隔离工作树中修改，保留无关改动；本地产物放入 `.artifacts/`，禁止提交密钥与未跟踪产物。`.agents/skills/` 纳入版本控制，`.agents/worktrees/` 仅作本地工作树。

所有检查一律通过 [mise 任务](mise.toml) 执行（避免裸跑 `uv run pytest` 导致 `syntax/node_modules` 缺失误报），并仅报告实际运行过的结果：

- `mise run check`：只读静态门禁与 `mise` 任务校验。
- `mise run test`：依次运行 `test:python`、`test:spec`、`test:syntax` 与 `test:proofs`。

## 维护者 Skill

按需阅读 `.agents/skills/` 下的仓内技能：

- [全仓非形式化质量与一致性审查](.agents/skills/spore-spec-audit/SKILL.md)：用于语言规范设计冲突、符合性案例与双栈单测冗余、检查门禁盲区以及工程架构与文档漂移审查（不覆盖 Agda 证明本身正确性）。

更多规范权威表与提交流程见 [README.md](README.md) 与 [CONTRIBUTING.md](CONTRIBUTING.md)。
