# 符合性套件与接入协议

本目录保存 Spore 的规范性符合性案例（[cases/](cases/)）和机器可读协议 Schema（[schema/](schema/)）。当前只有一个规范目标，不定义语言 profile。

## 观察层与要求强度

| 层 | 观察内容 | 比较规则 |
| --- | --- | --- |
| `syntax` | 是否被 `Spore.Module` 完整接受；结构对是否同构 | 精确布尔值（`accepted` 或 `same`），不规定内部 AST |
| `static` | 模块合法性及可选绑定类型 | 精确接受/拒绝；类型按打印字符串精确比较 |
| `dynamic` | 指定绑定求值结果（零参 `~>` 函数为调用一次返回值） | 仅接受 `ok` 且值字符串精确相等 |
| `contract` | `C-*` 选择点取值 | 与实现清单声明一致 |

案例缺省 `requirement = "must"`，另有 `may` 与 `implementation-defined`（仅约束 `contract` 选择点）。`C-diag-text` 当前固定 `unspecified`，`C-uncovered` 允许声明 `unknown` 或 `checked`。无法判断记为 `unknown`（未覆盖），进程崩溃记为 `crashed`（实现失败）。

## 案例与数据格式

- **案例目录**：`cases/{syntax/{reject,accept,structure},static/{reject,accept},dynamic/ok}/`。`syntax/accept` 配同名 `.cst.json` 金树；除结构对外源码与 `.toml` 同名。
- **案例 TOML 字段**：`rules`（已登记规则 ID）、`[[binding]]`（`name` 及 `type`/`value`）、`left`/`right`/`same`（结构对）、`requirement`/`choice`/`allowed`/`consistency`、`[context]`（`standard_module` 或 `user_module` 之一）。
- **哈希算法**：`source_sha256` 按 `sources` 顺序追加原始字节和 `0x00` 后做 SHA-256；`grammar_sha256` 为 `spec/grammar/spore.ohm` 原始字节的 SHA-256。
- **清单与观察 JSON**：见 [case-list.schema.json](schema/case-list.schema.json) 与 [observations.schema.json](schema/observations.schema.json)。
- **实现清单**：`implementations/<name>.toml` 含 `name`、`version` 与 `[choices]`（对应 `rules.toml` 中的 `C-*` 项）。本仓库不常驻空 `implementations/`、`evidence/` 或 `progress/` 目录，工具在显式传入或执行 `record`/`progress --write` 时按需创建。

## 运行与校验命令

```bash
uv run --frozen spore-spec check                      # 校验案例形状、文法、金树、结构对、声明头与绑定
uv run --frozen spore-spec check-headers <FILE.sp>    # 检查单文件声明头
uv run --frozen spore-conform list --json             # 输出案例清单
uv run --frozen spore-conform check <FILES_OR_DIRS>   # 判定外部观察 JSON
uv run --frozen spore-conform record <FILES_OR_DIRS>  # 仅在零失败时录入通过观察
uv run --frozen spore-conform progress REPORT --examples <DIR> [--write]
```

退出码：`0` 通过，`1` 案例/观察矛盾或进度倒退（或只读 `progress` 缺少基线），`2` 参数或格式错误，`3` `check-headers` 返回 `unknown`。

## 证据分诊与特殊上下文

- 与预期矛盾的观察一律不入库：确认实现问题则报给实现仓库；确认案例或规范问题则按规则 ID 修改规范后重跑。`stale` 与 `unknown` 不阻断 CI。
- 列表案例使用 [S-list-literals](../semantics.md#s-list-literals) 约定的标准库 `List`；原语归属案例（`primitive-*`）由清单中的 `context` 指示包与模块身份；`task-race-order` 须保持 [D-task](../semantics.md#d-task) 规定的提交与应答顺序（形式化模型见 [proofs/Task/Cancellation.agda](../../proofs/Task/Cancellation.agda)）。
