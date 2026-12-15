# 语法桥接器

## 解析与投影

[cst.mjs](cst.mjs) 导出的 `createParser(grammarSource)` 编译一次文法。对每份源码调用 `match(source, "Module")`。成功后可从同一次匹配取得原始金树 `cst()`、运算符消解后的 `shape()`，或带半开 UTF-8 字节区间的 `sourceTree({ maxNodes, maxDepth })`。失败结果携带 `diagnostic`。Proof 用带区间的树展开声明并重检证书。解析器提供实际引擎版本和文法 SHA-256。

`match.operatorBindings(modules)` 返回与 `shape()` 相同的分组树 `tree`、当前源码的登记及用到的预设登记 `declarations`，以及从前缀或中缀节点到其声明的 `uses`。预设优先级和目标取自 [builtin.sp](../spec/stdlib/builtin.sp)，固定关系单独处理。声明与使用点按节点身份关联，结构树可以独立序列化。

[名字绑定](overload-bindings.mjs)同时给出当前声明和引用的具名集合 `overloads`、集合引用到声明的 `named`、直接调用节点到声明的 `calls` 以及公开名字表 `exports`。可选的 `modules` 用 `Map` 把模块名映射到已解析的 `exports`。例如传入 `new Map([["os", os.exports]])` 可保留 `os.open_dir` 与再导出项的身份。这里只跟踪已有的词法绑定和公开路径，完整的包装配、可见性与类型检查仍由调用方负责。

[checkCalls(bindings, facts, canWiden)](operators.mjs) 检查登记与候选，返回按出现点选择一次的 `lowerCall(node)`，并保留 `checkOperators` 入口。`facts` 以分组树上的节点为键。目标表达式使用 `{ inputs }` 提供有序的显式输入数组，实参使用 `{ type }`，定义相等的类型须用同一身份表示。`canWiden` 只回答已核验的上行转换。候选有未定输入或标明 `dependentInputs: true` 时拒绝。限定访问涉及容器参数代入时，引用节点的 `specialization` 须提供代入后全部候选的判断表，每项可用 `callee` 指明代入后的目标。

所得 `Call` 的 `callee` 和 `args` 交给普通应用检查。缓存只固定目标，不缓存运行时的值。[普通调用](overloads.test.mjs)和[运算符](operators.test.mjs)测试验证给定类型判断下的选择。接口不推断任意源码的类型或证明前置条件。

`primitive type` 在 CST 与 `sourceTree()` 中使用普通的 `TypeDecl`，直接子节点 `primitiveKw` 标明来源。其类型头和成员仍可按普通类型读取。函数和值的带来源签名在 CST 中按 `fn` 或 `static` 分支，保留 `SourceModifier`。供 Proof 使用的 v1 `sourceTree()` 按语义来源投影为 `AxiomDecl` 或 `PrimitiveDecl`，各自保留值／函数签名和源码区间。

Python 套件使用同一工具的 `--batch`。标准输入为 `{"version":1,"inputs":[{"source":"type T;","mode":"recognize"}]}`，也可用 `path` 指定源码文件。`results` 按输入顺序返回每份源码的 `accepted`、`message` 和 `tree`。`recognize` 跳过树投影，`cst` 和 `shape` 分别用于金树与结构对。语法拒绝是一项结果，工具故障使整个批次失败。

对模块调用 `match.documentation()`，或在批量请求中选 `documentation`，可按[文档注释的归属](../spec/syntax.md#文档注释)取得文件说明 `module` 和按源码顺序排列的 `declarations`。每项包含相对模块的名字、种类、签名、可见性、整个声明的 UTF-8 字节区间 `[start, end)`、`docstring` 及[声明属性](../spec/syntax.md#声明属性)。提取诊断列在可选的 `errors` 中。缺少文字时对应值为 `null`。公开及受限公开声明会列入结果，工具沿可见容器和透明的分支组访问成员。`spore-spec check` 对随仓库供应的标准库模块检查这些文档。

[词法扫描](block-strings.mjs)在 Ohm 匹配之前配对等宽的块分隔符并检查缩进。CST 保留原文，`shape()` 按值比较，`sourceTree()` 中的 `blockString` 还提供宽度 `width`、正文 `value` 和去缩进后每行开头在源码中的 UTF-8 字节偏移 `offsets`。

声明还提供用于[译文复核](../spec/stdlib/translations.md#复核什么)的 `tokens` 和区分签名与实现的 `definition`。显示签名可能省略字段默认值或公开值的初始化表达式，复核时使用词法单元。

原始 CST 保留 `ModuleDoc` 和 `Attribute`，`shape()` 与默认的 `sourceTree()` 省略它。批量模式 `bindings` 单独提供案例顶层的 `fn` 和 `static` 名字及字节区间。选择示例时可借此定位没有公开导出的绑定，无需把私有声明加入公开索引。

## 声明头检查

`match.headers()` 从带区间的源码树检查本地声明头。批量模式 `headers` 的 `accepted` 仍指语法识别结果，识别成功后从 `tree.status` 和 `tree.diagnostics` 读取声明头结论。[隐式参数检查](inferability.mjs)按绑定逐一查找来源，仅在确定无来源时附加 `severity: "warning"`、`code: "W_IMPLICIT_UNINFERABLE"` 的诊断。已知有来源或仍需展开时不发出诊断。警告不改变 `tree.status`。分析 `as type` 与 `as fn` 时，解释体使用定义处的作用域，实参保留各自的绑定。运行 `node --test syntax/headers.test.mjs` 可核对解释归约、同名遮蔽、常值族和字节区间。检查边界见[套件指南](../spec/conformance/README.md#声明头检查)。

`E.op(args)` 与成员调用共用语法树。[作用层级检查](effect-levels.mjs)按本地绑定识别接口。`handle` 中的正常结果臂沿用 `MatchArm`，操作臂 `HandlerArm_operation` 保留 `OperationRef`、参数模式、`Resumption` 和臂体。[续延检查](handlers.mjs)只跟踪该绑定的自由出现，拒绝跨闭包捕获、当值传递、错误的应答个数和单条路径上的重复调用。运行 `node --test syntax/handlers.test.mjs` 可核对示例。

## 条件与精化展开

[条件展开](conditions.mjs)给出 [S-if](../spec/semantics.md#s-if) 的可执行示例。`lowerConditional(node, facts)` 接受同一次 `sourceTree()` 投影中的 `if` 节点和以源码节点为键的 Map。裸主语须给出已展开别名、实例化后的静态类型 `type`。类型实例用 `declaration` 指向源码声明。普通类型只取自身的模式。精化、记录投影与一般子类型关系不传播模式。显式条件保留原主语和模式。

`defaultMatch(declaration)` 读取直接声明的 `{ pattern }`。`indexDefaultMatches(root)` 在原类型及其词法分支中检查重复声明、覆盖、绑定与构造头形式。默认模式只允许静态路径，可以带层级和静态族实参。普通显式条件中的构造头仍可以计算，进入证据类型时需给出 `pure` 与 `total`。如 `List[Int].Item { ... }` 的判断挂在 `List[Int].Item` 上，直接名字和限定名无需额外判断。

检查归纳家族时，在 `facts` 中为根模式的记录节点提供已解析的 `head`，再调用 `specializeDefaultMatches(root, facts)`。该函数以声明身份定位构造分支，将有效测试写入每个适用分支声明的 `defaultMatch` 判断。调用方须先按 [S-safety](../spec/semantics.md#s-safety) 检查两臂。已确定的成败展开为绑定一次主语后选择相应结果，未确定的字段测试保留原模式。测试手工提供解析后的构造声明与静态类型，完整的别名解析、索引一致性和依赖消去检查仍由调用方负责。用 `node --test syntax/conditions.test.mjs` 单独检查。

[条件测试](conditions.test.mjs)使用 `lowerConditionType(node, facts)` 将前缀 `when (C)` 展开为叶子取 `Unit` 或 `Empty` 的匹配树。`lowerRefinement(node, facts)` 为后缀 `A when C` 绑定 `self`，并用同一展开构造一层标准精化记录。进入类型的每项主语和计算型模式头都须有纯性与终止判断。普通与具名 `if` 都可在每个条件节点上提供 `resultFamily`，即针对该步实际匹配主语、在此前成功分支中已检查的结果族。具名形式为这个动机添加证据转换，仍在新主语处应用原结果族。若某步结果不依赖主语，具名形式可用 `if` 节点的常量 `resultType`。测试可沿实际分支检查绑定的证明项。`lowerPattern(pattern, facts)` 按已知期望类型 `expected` 和记录头的类型 `head` 展开子模式。同一类型实例使用同一对象。完整证据搜索和内核类型核验由实现负责。

[记录规则](records.mjs)用 `recordRules(declaration, fields)` 读取当前声明。fields 是按依赖顺序排列、已特化的字段 Map。只有 `method` 引入当前实例的 `self`。[作用域检查](receivers.mjs)按源码节点记录裸名绑定，先处理局部遮蔽，字段默认值不能访问当前实例。声明头检查可以核对本地名义目标、上界和投影字段的保持。外部类型、一般等式与程序的全定义性仍交给展开器。

`lowerRefinement` 从后缀节点的判断取 `instantiate(base, family)`，由调用方用标准库声明实例化。模式展开只看当前记录的 `projection` 和 `fields`。`lowerRecordGap(pattern, facts)` 读取 `expected`、残余分支归约后的 `fieldTypes` 和可选的拆分字段 `split`，只有可访问的独立空类型字段能补臂。显式记录缺口传入已经拆开的字段。

`lowerRecord(subject, target, facts, check)` 先检查原类型与已核验的转换，再尝试投影和目标自己的 `from`。调用方用规范化类型对象表示定义相等，提供有序字段及选定的默认值。普通构造检查器的 `unify` 可在整个记录上解洞，`validate` 复核结果。`evidence` 提供当前目标的局部证据、实际触及的投影和可选的有限组合器 `derive`。合成器按独立字段的依赖集合 `dependsOn` 筛选候选，调用 `instantiate` 取得实际类型，按规范项 `normal` 或调用方提供的 `normalize` 合并同级解。歧义诊断带有 `goal` 和 `candidates`，候选保留声明名和可用的源码区间。参见[可执行案例](records.test.mjs)。这些接口验证给定判断上的展开，不代替一般统一或内核检查。

## 整数分类

[整数消去](integers.mjs)实现 [S-integer-model](../spec/semantics.md#s-integer-model) 的两个引入和一次分类。调用方先核验原语身份和类型。`ofNat(n)` 与 `negSucc(n)` 对闭自然数返回紧凑的 BigInt，对开放项保留已知符号。`intInductor(C, p, q, x)` 只调用选中的分支，对中性 x 保留动机、分支与主语。[符号分类与大整数对照](integers.test.mjs)按符号方程独立核对闭项，普通加法和比较的定义以 [builtin.sp](../spec/stdlib/builtin.sp) 为准。

## 整数除法与取余

[闭项归约](integer-division.mjs)给出 [D-lit](../spec/semantics.md#d-lit) 的可执行示例。`reduceIntegerDivision(x, y)` 接收已核验的两个闭整数的 BigInt 值，返回 `quotient` 和非负的 `remainder`。调用前按 [S-integer-division](../spec/semantics.md#s-integer-division) 通过普通记录构造核验 `Int.NonZero`。未确定的操作数保留在核心项中。直接提交零除数属于归约器输入错误，不能作为 Spore 的求值结果。

## 隐式解释展开

[解释展开](interpretations.mjs)使用同一份 `sourceTree()` 上的判断。对每个类型或分支调用 `interpretations(owner, facts)`，即使它没有使用处。位置解释的 `AsDecl` 按 `typeKw` 或 `fnKw` 固定位置。`superKw` 单独交给记录规则。定义体的判断给出 `type`（推断或检查后的类型）、`pure` 和 `total`。有显式注解时，`ValueSignature` 内的表达式还要用 `facts.get(target).denotes` 提供归约后的类型，与已检查的定义体类型共用对象。返回的 Map 按 `Universe` 和 `FunctionType` 索引直接声明。结果类别不符、缺少判断或同类重复都在声明处报错。

`lowerInterpretation(subject, demand, facts)` 的 subject 是原源码中的接收者。需要类型时传 `"type"` 或已确定的宇宙对象，应用的被调用位置传 `"function"`。其他期望类型（包括函数值的类型）和未知目标 `undefined` 均不请求解释。接收者判断提供静态类型 `type`（实例通过 `declaration` 指向声明）、从规则到实例化目标的 `targets` 和可选的已核验子类型转换项 `coercion`。只需给出选中规则的实例化目标。定义相等的类型共用对象。

运行 `node --test syntax/interpretations.test.mjs` 可检查声明分类、位置选择、转换冲突和单次绑定。类型归约、依赖代入、全定义性证明及展开后的实参和宇宙层级检查由调用方负责。

## 作用派发

[处理器示例](effect-dispatch.mjs)以生成器表示已经展开的计算。运行 `node --test syntax/effect-dispatch.test.mjs` 对照 [S-handler](../spec/semantics.md#s-handler) 和 [D-handler](../spec/semantics.md#d-handler)。接口实例与集合参数使用绑定身份。测试手工供应已求解的集合和回调来源，不负责类型推断或完整源码求值。

每次 `handle` 为所处理的接口提供新身份。进入泛型函数时，`routeCallback` 返回本次调用的环境与回调。把这份环境传给函数体及其局部处理器。它按回调身份记录抽象来源的目标，回调自身只携带来源身份。转交时保留已知来源，未确定的重叠来源报错。返回的函数在新的调用环境中执行，不能把原处理器带出作用域。

[清理示例](defer.test.mjs)沿用同一派发模型。`block` 将延迟动作按块保存，`{ discard: arm }` 表示显式放弃，普通臂在退出前仍持有未调用的续延。展开区段时用每个处理器私有的标记穿过挂起的计算，仍由原处理器驱动清理请求。模型以 `undefined` 表示 Unit。正在展开的处理器要求应答者直接交回恢复标记，可检测丢弃应答、改写返回值和恢复后继续发请求的路径。静态尾位置、全路径完成条件与宿主保证仍须由实现核验。

## 参数擦除

[擦除示例](erasure.mjs)在已经检查的核心项子集上先核验 [S-erased-parameter](../spec/semantics.md#s-erased-parameter)，再执行 [S-erasure](../spec/semantics.md#s-erasure)。运行 `node --test syntax/erasure.test.mjs` 可以比较擦除前后的值、请求顺序和形参布局。示例从源码参数组读取标记，手工建立对应的核心项。省略的实参已填入，纯类型引用留在逻辑项中。工具不从源码推断类型、证明或作用。

```js
import { erase } from "./syntax/erasure.mjs";

const index = { name: "index", params: ["b", "x"], body: { steps: [], result: "b" } };
const { inputs, runtime } = erase([index], { entries: ["index"] });
// inputs.get("index").params 为 ["ω", 0]，runtime[0].params 为 ["b"]。
```

- 每个函数的 `params` 和可选的 `captures` 使用独立绑定名。`body` 按顺序给出 `steps` 和结果引用 `result`。每步是独立对象，包含 `op`、`bind` 和可选的 `args`。操作数只能引用已有绑定。调用者、实参和字段初值已经按原求值顺序分别绑定。
- `parameterContract(group)` 从源码树的一组形参读取显式标记，`fieldQuantity(declaration)` 从 `InstanceField` 读取字段擦除标记。核心函数的 `contract` 按形参顺序给出数量，如 `["ω", 0]`。`callbacks` 按形参或捕获名给出回调契约，如 `{ f: ["ω", 0] }`。未提供时保守处理。检查覆盖所有定义和分支，禁止运行时读取已擦除输入或字段，允许直接转发到承诺擦除的参数或字段、在纯全擦除表达式（`erased: true`）中转换证据以及在 `Empty` 上做零分支空消去（`arms: []`）。
- `call` 用 `target` 指向已知定义。`closure` 的 `args` 依次对应目标的捕获，`apply` 首项是函数值。闭包入口与 `exported` 函数按公开契约保留未标记的输入。`branch` 的各个 `arms` 是独立结果块；`arms` 为空表示零分支空消去。源码中的操作请求在核心项中用 `perform`，原语用 `primitive`，逻辑假设用 `axiom`，常量用 `const`。带处理器的源码须在处理器边界内保持执行顺序，本示例仅借测试回调模拟请求与中止。
- `record.fields` 与 `args` 逐项对应，`get.field` 标明投影目标。字段按布局和声明身份唯一命名。显式声明为 `erased field` 的字段列入 `erasedFields`，即使在独立编译下也保持数量 0，读取结果自动继承擦除限制。未标注字段只有调用方已经证明所有消费者已知时才能列入 `closedFields`，其余保守保留。
- `entries` 指定入口。`facts` 是以指令对象为键的 Map。请求和原语可用 `contract` 提供已核验的参数契约，产生函数值的步骤可用 `callback` 提供其已核验的签名。擦除只接受已通过[安全检查](../spec/semantics.md#s-safety)的 Core。只有已核验的 `pure` 和 `total` 都为 true，才能省去结果无需求的调用或原语。缺失判断保留执行。`perform` 始终按原控制流执行。
- 返回的 `inputs`、`steps` 和 `layout` 分别按函数名、原指令和字段身份给出需求，数量用 0 和 `"ω"` 表示。`runtime` 给出精简后的函数和调用，`bind: null` 表示执行后丢弃结果。原核心项保留供逻辑检查使用。
