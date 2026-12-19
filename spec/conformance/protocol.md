# 实现接入协议

本文规定套件读取和输出的数据格式。语言要求见[符合性正文](../conformance.md)，运行与提交流程见[套件指南](README.md)。所有工具与资源使用同一份 spore-spec checkout。

## 案例

目录名是管线停层和该层结果。一份源码只出现一次，TOML 与它同目录。

```text
cases/syntax/reject/      文法拒绝
cases/syntax/accept/      只检查具体语法，并对照同名 .cst.json 金树
cases/syntax/structure/   同构或异构对，不进入语义管线
cases/static/reject/      文法接受，静态拒绝
cases/static/accept/      文法接受，静态接受；可列出绑定的类型
cases/dynamic/ok/         跑完动态；每个 binding 同时给出类型和值
```

一个案例是一份程序加它的停层，不是单独一个结论。沿管线的语法、类型、值和选择点观察共用这个案例 ID。语法接受或拒绝案例的 ID 是 `.sp` 文件名去掉扩展名；TOML 案例使用 `id`，缺省为文件名去掉扩展名。ID 在全部案例中唯一。

| TOML 字段 | 含义 |
| --- | --- |
| `left` / `right` / `same` | 结构对的两份源码及预期是否同构；源码相对该 TOML |
| `rules` | 案例引用的已登记规则 ID |
| `[[binding]]` | `name`，以及适用的 `type` / `value`。类型属于静态观察，值属于动态观察；零参运行时函数 `fn name() ~> T` 在 `dynamic/ok` 中静态观察函数类型，动态观察调用 `name()` 一次的返回值 |
| `requirement` | `must`（缺省）、`may` 或 `implementation-defined`；后两者只约束选择点观察 |
| `choice` / `allowed` / `consistency` | 选择点、允许结果与一致性约定。选择点须列入该程序的 rules 并登记为 contract 规则 |
| `[context]` | 可选的包/模块装配上下文，仅含 `standard_module` 或 `user_module` 之一 |

停层由目录决定，toml 不写 `expect` 或 `source`。除结构对外，源码是同目录、同名的 `.sp`。

## 案例清单

`spore-conform list --json` 输出一个对象，包含 `grammar_sha256` 和 `cases` 数组。每个案例包含：

```text
id                  稳定案例 ID
stop                停层目录，如 dynamic/ok
layer               stop 的第一段：syntax / static / dynamic
sources             相对仓库根目录的源码路径列表
claims              沿管线要提交的观察；每项含 layer、kind，以及适用的 expect / binding / choice
context             可选，包与模块装配上下文（standard_module 或 user_module）
source_sha256       按清单顺序计算的源码内容哈希
grammar_sha256      spec/grammar/spore.ohm 的内容哈希
```

源码哈希按 `sources` 顺序将每个文件的原始字节和一个 NUL 字节（`0x00`）追加到 SHA-256；空源码列表得到空字节串的 SHA-256。文法哈希是 `.ohm` 原始字节的 SHA-256。文件路径不参与哈希，因此目录迁移不会改变内容哈希。

清单描述运行对象与观察目标，具体预期保存在案例中。实现按清单运行并提交观察，判定由套件负责。

## 实现清单

每个 checker 对应 `implementations/<name>.toml`：

```toml
name = "example-compiler"
version = "0.1.0"

[choices]
C-diag-text = "unspecified"
C-uncovered = "unknown"
```

选择必须符合规范登记的 `C-*` 选择点。该片段展示文件格式，不代表已有实现通过。

## 观察 JSON

观察文件包装为 `{ "observations": [ ... ] }`。每条观察含以下字段：

```text
subject.case              案例 ID
subject.source_sha256     清单给出的源码哈希
subject.grammar_sha256    清单给出的文法哈希
claim.layer               syntax / static / dynamic / contract
claim.kind                accept / structure / type / value / choice
claim.binding             可选，观察针对的绑定
result.status             ok / rejected / unknown / crashed
result.observed           观察对象，见下表
result.rules              可选，覆盖统计用的规则 ID
checker.name              对应实现清单的名字
checker.revision          产生观察的实现版本
```

| 观察 | `result.observed` 中的字段 |
| --- | --- |
| 语法接受或拒绝 | `accepted`：布尔值，状态相应为 `ok` 或 `rejected` |
| 语法结构 | `same`：两份源码是否同构 |
| 静态类型 | `type` 为指定绑定的类型字符串 |
| 动态值 | `value`：指定绑定的值字符串（对零参 `~>` 函数绑定，为调用一次的返回值字符串） |
| 符合性选择 | `choice`：选择结果字符串 |

当前类型与值使用案例中的打印表示。例如 `"42"`、`"Nat.Zero {}"`、`"Point { x: 1, y: 2 }"`。套件对字符串精确比较，不执行源码或归一化任意表达式；数字 `42` 不能代替字符串 `"42"`。实现应提供观察值，`matched` 标志不参与值判定。

列表案例使用 [S-list-literals](../semantics.md#s-list-literals) 指定的标准库 List 上下文，不在每份程序内重新声明同名类型。类型打印为 `List[A]`，动态预期使用 `List[A].Empty {}` 与嵌套的 `List[A].Item { value: ..., rest: ... }`。尚未供应标准库或推断实现时应报告 `unknown`，不能把语法识别当作相应静态或动态观察。

`platform-connect` 通过普通应用记录和纯连接函数观察回调何时执行。`platform-entry-mismatch`、`platform-eager-connect` 与 `platform-unselected-host` 分别验证应用实参、连接纯度和普通模块的定义完整性。这些单文件案例不涉及真实平台包的选择。完整装配另须验证来源、目标、双向签名、模块可见性和两个实例交错调用。[平台契约](../semantics.md#s-platform)

`task-race-order` 用驱动把提交、清理、取消结果与胜者值依次写入十进制数位。每个零参数绑定独立运行。阻塞与可暂停实现须遵守相同的[应答顺序](../semantics.md#d-task)。可另用[分步参考模型](../../syntax/executor.test.mjs)检查暂停期间的中间状态。

原语归属案例由实现装配包和模块上下文。`primitive-outside-builtin` 作为标准库的 `os.sp`，验证模块归属错误时必须拒绝声明。`primitive-user-builtin` 和 `primitive-user-builtin-path` 分别作为用户包的 `builtin.sp`，验证同名模块不能声明 `Id` 或 `Path` 原语。`primitive-annotation-must-be-type` 和 `primitive-static-id` 替换标准库的 `builtin.sp`，分别检查成员的结果注解和原语声明种类。实现尚不能供应所需上下文时报告 `unknown`。[S-primitive](../semantics.md#s-primitive)

`builtin-preloaded-names` 和 `path-isset` 直接使用[预加载的声明](../stdlib/builtin.sp)。`builtin-qualified-names` 验证限定访问和透明别名保留原声明身份。`builtin-shadowing-and-import` 验证本地绑定可以遮蔽裸名，`~=` 和 `~~` 的展开目标保持不变。`qualified-paths` 验证 `os.Path` 与预加载的 `Path` 可以同时使用。`module-imports` 识别单个模块名，`import-member` 在语法阶段拒绝成员导入，`import-unqualified-task` 与 `private-module-import` 在静态阶段分别检查裸名和导入项的可见性。`builtin-module-not-in-scope` 要求拒绝未导入模块就使用 `builtin.*`。`removed-cubical-module` 仅供应标准库，要求拒绝对已移除模块的导入。

动态观察只接受 `ok` 与规定的值。报告运行时失败的观察不能通过，即使同时包含期望值也一样。`unknown` 表示未覆盖，`crashed` 表示实现失败。源码或文法哈希过期时，该记录记为 `stale` 并报告为未覆盖，不阻断。

## 证据记录

通过的观察保存到 `evidence/<layer>/<case-id>/<checker>.json`，仍以 `observations` 数组包装。记录保留 `subject`、`claim`、`result`、`checker`，并追加 `confirmed_revisions` 确认版本列表及 `stale` 标记；判定不落盘，检查时重新计算。

同案例、层、源码哈希、claim 种类、状态、观察和 checker 名的重复观察追加确认版本，不新增记录。内容哈希变化导致旧观察过期；检查以当前哈希为准，不依赖保存的 `stale` 标记。矛盾记录的处理见[分诊流程](README.md#证据与分诊)。

## 示例进度报告

编译器对显式指定的示例目录中全部 `*.sp` 给出报告。Spore 设计示例由相邻 Lab 的 `examples/` 保存：

```text
checker.name / checker.revision
examples.<stem>.syntax|static|dynamic|contract = pass | uncovered | fail
```

`<stem>` 是示例文件名去掉 `.sp`。报告中的示例集合必须与 `--examples` 指定的非空目录完全一致；缺省的层按 `uncovered` 处理。

`spore-conform progress REPORT --examples ../spore-lab/examples` 比较 `progress/<name>.toml`，不写文件；尚未建立基线时提示使用 `--write`。`progress REPORT --examples ../spore-lab/examples --write` 首次可以建立基线，此后先校验报告并检查旧基线：

- 按 `fail < uncovered < pass` 比较仍存在示例的每一层；任一倒退都拒绝整份更新，保留旧文件。
- 新增示例从报告录入；已从当前目录删除的示例退出基线。
- 报告无效时不写入，已有失败状态保持不变也不算倒退。

进度基线使用 TOML，以 `[examples."<stem>"]` 表记录四层状态。该基线属于实现的进度记录，不代替规范性观察证据。

## 命令结果

成功返回 `0`，案例或观察矛盾以及进度倒退返回 `1`，输入文件或格式等使用错误返回 `2`。只读进度检查尚无基线时返回 `1`。未覆盖与过期证据不使符合性检查失败。
