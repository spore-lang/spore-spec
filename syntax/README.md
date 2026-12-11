# 语法桥接器

## 解析与投影

[cst.mjs](cst.mjs) 导出的 `createParser(grammarSource)` 编译一次文法。对每份源码调用 `match(source, "Module")`。成功后可从同一次匹配取得原始金树 `cst()`、运算符消解后的 `shape()`，或带半开 UTF-8 字节区间的 `sourceTree({ maxNodes, maxDepth })`。失败结果携带 `diagnostic`。Proof 用带区间的树展开声明并重检证书。解析器提供实际引擎版本和文法 SHA-256。

带来源修饰符的签名在 CST 中按 `fn` 或 `static` 分支，保留 `SourceModifier`。供 Proof 使用的 v1 `sourceTree()` 按语义来源投影为 `AxiomDecl` 或 `PrimitiveDecl`，各自保留值／函数签名和源码区间。

Python 套件使用同一工具的 `--batch`。标准输入为 `{"version":1,"inputs":[{"source":"type T;","mode":"recognize"}]}`，也可用 `path` 指定源码文件。`results` 按输入顺序返回每份源码的 `accepted`、`message` 和 `tree`。`recognize` 跳过树投影，`cst` 和 `shape` 分别用于金树与结构对。语法拒绝是一项结果，工具故障使整个批次失败。

## 声明头检查

`match.headers()` 从带区间的源码树检查本地声明头。批量模式 `headers` 的 `accepted` 仍指语法识别结果，识别成功后从 `tree.status` 和 `tree.diagnostics` 读取声明头结论。检查边界见[套件指南](../spec/conformance/README.md#声明头检查)。

## 条件与精化展开

[条件展开](conditions.mjs)给出 [S-if](../spec/semantics.md#s-if) 的可执行示例。`lowerConditional(node, facts)` 接受同一次 `sourceTree()` 投影中的 `if` 节点和以表达式节点为键的 Map。裸主语须给出已展开别名、实例化后的静态类型 `type`。只有类型和分支声明提供默认规则，精化不会继承基础类型的规则。规则的计算还须给出已核验的 `pure`、`total`，委托时同时给出结果类型。它构造普通绑定和匹配树，保留原始名字引用与失败分支的作用域。测试显式供应这些前提，不据此推断任意程序的纯性、终止性或求值结果。用 `node --test syntax/conditions.test.mjs` 单独检查。

默认规则和 `when` 模式中的构造头若含有调用或泛型应用，也须为整个头表达式给出 `pure` 和 `total`。例如 `List[Int].Item { ... }` 的判断挂在 `List[Int].Item` 上。直接引用的名字和限定名（如 `Bool.True`）无需额外判断。

`lowerRefinement(node, facts)` 接受带 `Refinement` 的表达式，要求原主语也具备 `pure` 和 `total`。若基础类型表达式的 `denotes` 已给出，则保留其展开别名后的类型身份。它与 `if` 共用条件展开，成功和失败分支分别引用标准库的 `Unit` 与 `Empty`。`lowerPattern(pattern, facts)` 可单独用于普通匹配。要观察精化值，给具体子模式提供规范化的期望类型 `expected`，精化层以 `{ kind: "Refined", base }` 表示，记录模式另给已经解析的构造头类型 `head`。同一类型实例使用同一对象。例子见[条件测试](conditions.test.mjs)。这些接口演示给定判断后的展开，完整的分支证据推导仍须由类型检查器实现。

`lowerRefinementGap(pattern, facts)` 展示[精化覆盖](../spec/semantics.md#s-refinement-coverage)的最后一步。调用方提供未覆盖的基础模式、该位置的精化类型 `expected` 和在该分支上下文中归约过的 `validType`。只有标准库 `Empty` 可以触发空消去。接口不负责枚举缺口或计算类型的正规形。
