# 符合性套件

套件把[规范规则](../README.md)对应到案例，接收实现观察并进行判定。要求强度与允许的实现差异见[符合性正文](../conformance.md)，文件字段见[接入协议](protocol.md)。

## 内容与职责

| 目录 | 内容 |
| --- | --- |
| [cases/](cases/) | 给实现运行的规范性案例；目录是管线停层 |
| [implementations/](implementations/) | 实现名字、版本与 `C-*` 选择 |
| [evidence/](evidence/) | 与预期一致的观察记录 |
| [progress/](progress/) | 各实现对设计示例的四层进度基线 |

`spore-spec check` 验证案例形状、文法、CST 金树、结构对、声明头和示例语法。`stdlib` 组检查全部标准库模块的语法、公开文档、再导出目标、`spore` 围栏与[案例引用](../stdlib/README.md#示例与反例)。围栏只做语法识别。`spore-conform` 列出案例、判定观察、录入证据及比较进度。套件自身的回归测试放在 `tests/` 与 `syntax/`。

## 声明头检查

`spore-spec check` 的 `headers` 组检查标记 [S-where](../semantics.md#s-where)、[S-effect-universe](../semantics.md#s-effect-universe)、[S-implicit-parameter](../semantics.md#s-implicit-parameter) 或 [S-type-item-membership](../semantics.md#s-type-item-membership) 的静态案例。正例须返回 `ok`，反例须先通过语法识别再返回 `rejected`。`unknown` 不满足任一预期。检查结果只用于仓库内部回归，不写入实现观察。

可以单独检查一个模块。

```bash
uv run --frozen spore-spec check-headers spec/conformance/cases/static/accept/where-parameter-and-type.sp
```

对[隐式输入](../semantics.md#s-implicit-parameter)，检查器从显式参数和结果的已写类型追踪局部名义索引、函数箭头、回调作用和前序参数。对于本地结构，`as type` 和 `as fn` 都按定义处的作用域展开。检查器按位置代入所属类型和调用的实参，再分析归约后的表达式。若 `m(Int)` 归约为 `m.carrier`，单凭载体无法确定 m。若 `m(Element[m])` 归约为 `List[Element[m]]`，索引仍保留整份结构。

检查器支持直接给出的 lambda、简单本地类型族及当前结构上直接引用字段或定义 lambda 的 property。函数字段的默认值可被替换，不能当作固定的函数定义。缺少定义、参数组需要进一步求解或超过局部归约上限时，保留尚未确定的推断来源。确定无来源时，`check-headers` 在参数声明处显示 `W_IMPLICIT_UNINFERABLE`。仅有警告时返回 `ok`，退出码为 0。需要更多归约或外部声明才能判断推断来源时，不发出警告，也不因此返回 `unknown`。其他声明头诊断仍独立决定结果。

声明头检查不求解调用。标记 [S-generic-inference](../semantics.md#s-generic-inference) 的反例由实现检查具体应用，例如[省略结构值](cases/static/reject/implicit-structure-ambiguous.sp)和[常值族的占位实参](cases/static/reject/implicit-constant-family-hole.sp)。

检查器按词法作用域解析 `type` 和 `case` 的简写及 `where` 判断，检查主语、自身参数顺序、显式层级冲突和本地类型的显式泛型应用。当前类型或分支的 `:` 只能约束宇宙。已知的非宇宙目标报 `E_TYPE_UNIVERSE`，即使正文提供了全部同名成员。参数仍能引用结构类型，子类型关系仍需核验实例字段。对有显式名义类型标注的本地静态值，检查器可以核验结构实参和独立断言。`F[Int].label` 与 `F[Str].label` 分别代入自己的参数，同一类型下的不同结构值也保留各自的身份。

[作用层级检查](../../syntax/effect-levels.mjs)检查直接出现的集合参数、普通值位置、本地接口与操作的层级元数，以及直接量化无界类型的操作。对标有具体宇宙的作用箭头别名，可由局部签名、内建类型和已知类型实参计算主层级。对本地直接调用，若整个回调作用由一个集合变量接收，可用实参声明的调用上界或显式集合比较层级，检查多个参数共享的层级等式。外部、递归或需要展开的签名可报告 `unknown`。检查器不求解任意调用处的集合约束，也不证明层级泛化和请求树的健全性。

[作用与处理器](../semantics.md#s-effects)的语法、标签位置及右结合性有文法和结构案例。对能解析到本地接口的直接调用，检查操作名和层级实参。对 `E.op(patterns) => k => e`，[续延检查](../../syntax/handlers.mjs)区分本臂的直接调用与逃逸，顺序计算累加次数，`if` 和 `match` 的互斥分支取最大值。跨模块绑定、应答类型和模式穷尽性留给实现检查。静态观察可检查指定绑定的 [unused_effect](protocol.md#观察-json) 警告。文法识别和声明头检查不证明处理器良基、终止性或作用传播。

[清理语句](../syntax.md#g-defer)保留独立的结构节点。续延检查器拒绝在清理中捕获外围续延。[清理模型](../../syntax/defer.test.mjs)验证注册及展开中的具体执行路径。Unit 类型、作用传播、全路径终止、应答及尾恢复条件属于 [S-defer](../semantics.md#s-defer)，声明头检查不提供这些证明。

对[成员特化](../semantics.md#s-member-specialization)，检查器区分独立 field 和固定的 property、method。它检查本地重复声明、固定成员的重定义、公开要求变为非公开，以及可直接比较的具名类型、函数元数、[参数擦除标记](../semantics.md#s-erased-parameter)、输入与结果。不同继承路径上独立给出的固定实现需要额外的一致性证据。检查器不验证构造实参、成员定义体、依赖代入、纯性或终止性。示例见[再次特化](cases/static/reject/reopen-fixed-property.sp)和[擦除契约不匹配](cases/static/reject/erased-method-mismatch.sp)。

[核心项示例](../../syntax/README.md#参数擦除)检查显式承诺和运行时需求，覆盖未知回调和严格实参的执行顺序。声明头检查不验证函数体内对已擦除参数的全部使用。

限定函数声明和独立归属判断的正文在语法阶段拒绝。声明头检查器可以检查同一作用域内的类型项宇宙，以及带已知名义类型注解的具名成员和父视图。需要求解层级、量化前缀或计算项时报告 `unknown`。

对[默认匹配声明](../semantics.md#s-default-match)，文法只接受 `match P;`。声明头检查器能发现重复声明、词法分支覆盖、模式中的 `let`、计算型构造头、用形参选择构造头及对当前实例的非法引用。运行 `spore-spec check-headers spec/conformance/cases/static/reject/default-match-override.sp` 可查看覆盖诊断。构造头的最终解析、索引代入、可见性和完整的模式合法性由实现检查。分支特化测试和输入前提见[桥接器接口](../../syntax/README.md#条件与精化展开)。

对[解释声明](../semantics.md#s-interpretation)，声明头检查器按 `type`、`fn` 关键字查重，核对显式注解或简单投影可推断的结果类别。若可判定定义体和注解的类别不符，报告 `E_AS_BODY`。这项检查不比较完整的函数签名或宇宙层级。透明别名等仍需归约的目标报告 `unknown`。例如 `spore-spec check-headers spec/conformance/cases/static/reject/interpretation-value-target.sp` 会拒绝 `as type: Int = 42;`。给定归约后的目标和接收者判断时，可用[解释展开](../../syntax/README.md#隐式解释展开)核对使用位置及转换冲突。

精化条件列表的模式绑定、具名证据和 `_` 的使用以静态案例登记。条件展开测试会对已给定的纯性、终止性和静态类型判断生成匹配及具名证据项。完整的作用域、证据项类型及投影关系须由实现检查。

`ok` 只表示通过上述检查。检查器不推断省略的实参，不验证函数体、初值、证明或完整的宇宙形成条件。外部目标、需要计算的索引和无法判定的关系会报告 `unknown`。诊断中的 `[start, end)` 为从零开始的 UTF-8 字节区间。退出码 `0` 表示通过，`1` 表示语法或声明头被拒绝，`2` 表示参数或工具错误，`3` 表示 `unknown`。

## 接入一个实现

检出明确版本的 spore-spec，并在该 checkout 内运行工具。环境准备见[贡献指南](../../CONTRIBUTING.md#准备-checkout)。Rust 编译器尚未实现本规范，当前没有已录入的实现声明或观察证据。

1. 在 `implementations/<name>.toml` 声明实现名字、版本和每个 `C-*` 选择。
2. 运行 `uv run --frozen spore-conform list --json`，按输出清单运行实现。`sources` 相对 spore-spec 仓库根目录解析，源码读取与哈希计算必须使用清单对应的版本。
3. 按协议生成观察 JSON，用 `uv run --frozen spore-conform check <files>` 检查；路径参数可为文件或目录。
4. 用 `uv run --frozen spore-conform record <files>` 录入与预期一致的观察，审阅生成文件后提交 PR。
5. 在实现自己的 CI 中生成完整示例进度报告，先运行 `uv run --frozen spore-conform progress report.json --examples ../spore-lab/examples` 比较已有基线，再用 `--write` 更新。首次没有基线时直接使用 `--write` 建立。

从其他工作目录调用时可以使用 checkout 中的 `.venv/bin/spore-conform`；规范资源仍定位到该 checkout，输入文件路径按调用者工作目录解析。工具不自动启动或下载语言实现。

## 证据与分诊

预期由人写在 `cases/`，观察由实现提供。源码或文法改变后，旧观察可能成为 `stale`；套件报告它们，但不把未覆盖判为失败。

与预期矛盾的证据一律不入库，按以下路径分诊：

- 确认为实现问题：保持预期与规范，向实现仓库报告。含矛盾观察的整份提交被拒绝，提交方剔除后重提；本仓库不记录该实现的失败状态。
- 确认为案例或规范问题：修改对应内容并说明规则 ID，重新运行实现，得到一致观察后入库。
- 尚未完成分诊：暂不入库或合并。

`record` 会先检查全部输入，存在失败判定时不写入证据；没有失败时只录入通过的观察。去重与确认版本的规则见[协议](protocol.md#证据记录)。

## 持续集成

本仓库的阻断项是案例形状错误、文法或金树或结构对与案例及示例不一致，以及已录入证据与当前案例矛盾。未覆盖、`stale`、被测编译器自己的失败和示例语义进度不阻断本仓库。

实现仓库的 CI 另阻断该实现的示例进度倒退。`progress --write` 同样先检查倒退，通过后才写入；新增和移除示例按 `--examples` 指定的目录更新，不改变仍存在示例的比较标准。
