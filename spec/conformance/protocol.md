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
cases/dynamic/fail/       静态之后的规范运行期失败，或落在该叶子上的选择点
cases/dynamic/ok/         跑完动态；每个 binding 同时给出类型和值
```

一个案例是一份程序加它的停层，不是单独一个结论。沿管线的语法、类型、值和选择点观察共用这个案例 ID。语法接受或拒绝案例的 ID 是 `.sp` 文件名去掉扩展名；TOML 案例使用 `id`，缺省为文件名去掉扩展名。ID 在全部案例中唯一。

| TOML 字段 | 含义 |
| --- | --- |
| `left` / `right` / `same` | 结构对的两份源码及预期是否同构；源码相对该 TOML |
| `rules` | 案例引用的已登记规则 ID |
| `[[binding]]` | `name`，以及适用的 `type` / `value`。类型属于静态观察，值属于动态观察 |
| `[[binding]]` 内的 `unused_effects` | 可选，限 `static/accept`，按源码顺序列出应收到 `unused_effect` 警告的不同标签。空数组明确要求没有该警告 |
| `failure` | `dynamic/fail` 中规范规定的运行期失败种类 |
| `requirement` | `must`（缺省）、`may` 或 `implementation-defined`；后两者只约束选择点观察 |
| `choice` / `allowed` / `consistency` | 选择点、允许结果与一致性约定。选择点写在该程序的 toml 里，不另开目录 |

停层由目录决定，toml 不写 `expect` 或 `source`。除结构对外，源码是同目录、同名的 `.sp`。

## 案例清单

`spore-conform list --json` 输出一个对象，包含 `grammar_sha256` 和 `cases` 数组。每个案例包含：

```text
id                  稳定案例 ID
stop                停层目录，如 dynamic/ok
layer               stop 的第一段：syntax / static / dynamic
sources             相对仓库根目录的源码路径列表
claims              沿管线要提交的观察；每项含 layer、kind，以及适用的 expect / binding / failure / choice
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
C-div-zero = "runtime-failure"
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
| 静态类型 | `type` 为指定绑定的类型字符串。案例要求时同时提供 `unused_effects` 数组，按标签源码拼写与顺序精确比较，缺字段不能代替空数组 |
| 动态值 | `value`：指定绑定的值字符串 |
| 运行期失败 | `failure`：失败种类字符串 |
| 符合性选择 | `choice`：选择结果字符串 |

[警告案例](cases/static/accept/effect-unused-definition.toml)按绑定报告。给出 `unused_effects` 的观察仍用 `claim.kind = "type"` 和 `result.status = "ok"`，警告不改变签名。未实现检查时提交 `unknown`。

当前类型与值使用案例中的打印表示。例如 `"42"`、`"Nat.Zero {}"`、`"Point { x: 1, y: 2 }"`。套件对字符串精确比较，不执行源码或归一化任意表达式；数字 `42` 不能代替字符串 `"42"`。实现应提供观察值，`matched` 标志不参与值判定。

列表案例使用 [S-list-literals](../semantics.md#s-list-literals) 指定的标准库 List 上下文，不在每份程序内重新声明同名类型。类型打印为 `List[A]`，动态预期使用 `List[A].Empty {}` 与嵌套的 `List[A].Item { value: ..., rest: ... }`。尚未供应标准库或推断实现时应报告 `unknown`，不能把语法识别当作相应静态或动态观察。

原语归属案例由实现装配包和模块上下文。`path-isset` 在用户模块中通过 `import cubical;` 调用标准库的 `cubical.UniquePath`、`cubical.path_squash`、`cubical.path_symm`、`cubical.function_path_from_pointwise` 与原语 `cubical.path_transport`。`primitive-outside-builtin` 作为标准库的 `os.sp`，`primitive-user-builtin` 作为用户包的 `builtin.sp`，`primitive-user-cubical` 作为用户包的 `cubical.sp`，分别验证模块和包归属错误时必须拒绝声明。`primitive-annotation-must-be-type` 和 `primitive-static-id` 替换标准库的 `builtin.sp`，分别检查成员的结果注解和原语声明种类。实现尚不能供应所需上下文时报告 `unknown`。[S-primitive](../semantics.md#s-primitive)

`builtin-reexports` 使用标准库原文件，验证按需导入与再导出保留 `builtin` 中 `Id`、`refl`、公设与原语，以及 `cubical` 中 `Path`、反身见证与原语的原始身份。`builtin-preloaded-names` 与 `builtin-shadowing-and-import` 验证不写 `import` 时 `builtin` 内公开名字默认可用、可被本地绑定遮蔽且显式 `import builtin;` 后可按 `builtin.*` 访问；`builtin-module-not-in-scope` 要求拒绝未写 `import builtin;` 时的 `builtin.*` 引用；`cubical-not-preloaded` 要求拒绝未写 `import cubical;` 时直接按裸名使用 `Path` 等 `cubical` 声明。[标准库公共入口](../stdlib/builtin.sp)与 [cubical 入口](../stdlib/cubical.sp)

`unknown` 表示未覆盖；`crashed` 是实现失败，不能充当规范规定的 `failure`。源码或文法哈希过期时，该记录记为 `stale` 并报告为未覆盖，不阻断。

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
