# 待决策的设计问题

本文记录规范核对与 Agda 建模过程中发现的设计分歧、反例与边界，不修改规范正文、案例判定或预期结果。当前核对基线为已合入纯度分层（#54）与结构化任务（#55）后的 `main`。

## 正文与案例

### 后继宇宙声明

[拒绝案例](../spec/conformance/cases/static/reject/declared-universe.sp)只含 `static@<u> Universe: Type@<u + 1> = Type@<u>;`。[宇宙形成](../spec/semantics.md#s-universe)恰好给出这一归属。非累积性禁止额外提升，无法推出这项声明错误。

历史原型接受这一归属，将目标改为同层或再升一层才触发层级不匹配。待决定这里是否另有独立的名称或声明限制，以及用哪个程序固定拒绝边界。

### 括号里的匿名条件列表

```spore
fn between(a: Int, b: Int, c: Int) -> Bool {
    if (a < b, b < c) { true } else { false }
}
```

[优先级示例](../spec/syntax.md#g-precedence)用这段条件表达合取。[文法](../spec/grammar/spore.ohm)的 `IfExpr` 仅在 `NamedCondition` 引用 `GroupedConditions`，按[控制主语规则](../spec/syntax.md#g-if-match-subject)，匿名写法读成一个元组主语。它没有默认模式，且在求值元组时会执行两次比较。替换为带运行时副作用的主语时，后者直接影响短路行为。

去掉括号或写成 `if h: (a < b, b < c)` 均符合现行文法。待决定是否统一修改示例，或给匿名分组另定可与元组条件区分的语法。

### 普通 let 的模式可能失败

```spore
fn pick(flag: Bool) -> Int {
    let Bool.True {} = flag;
    1
}
```

[模式文法](../spec/syntax.md)允许带初值的解构，但尚未给普通 `let` 指定匹配失败时的行为。上例对 `false` 没有结果。若失败可以中止，就需要为纯函数类型与运行时行为规定明确约束。

单臂匹配的覆盖检查仅允许元组、单构造子及有证据排除剩余输入的模式。待决定用何种规则限制解构，以及失败是否必须显式给出分支。

### 非内置模块的纯原生实现

[操作系统库](../spec/stdlib/os.sp)以无体函数声明私有的 `encode_utf8`。按[定义完整性](../spec/semantics.md#s-definition-completeness)，它需要实现。按[原语规则](../spec/semantics.md#s-primitive)，这里也不能随意增加原语。这个缺口已经列入[待定设计](../spec/open-questions.md)。

字节范围证明仅覆盖编码器交出的每个字节，不能为整个外部编码器的正确性作证。待决定把接口放到内置模块、补充字符串消去，或定义可审计的纯原生接口。

## 递归数据

### 负出现能绕开直接调用图

```spore
type Bad { pub field run: Bad -> Empty; }
fn apply(x: Bad) -> Empty { x.run(x) }
static impossible: Empty = apply(Bad { run: apply });
```

若把含负出现的记录当成普通构造类型，只看具名函数体内的直接调用，`apply` 没有显式递归边。把自身装入字段后调用却无穷展开。证明系统若认可这个纯全入口便可得到空类型的闭项。[负出现反例](Data/Positivity.agda)用假定的构造和投影接口导出矛盾。规范保留了一般严格正性算法的选择。

待决定严格正性所涵盖的类型形成式、允许的嵌套族，以及用户提供良基表示时的核验界面。

## 纯度与任务边界

### `~>` 与立方路径内核的隔离

[纯度隔离定理](Purity/Lattice.agda)证明：在纯逻辑中任意两个 `Unit -> Unit` 函数满足 η 相等，而两个 `Unit ~> Unit` 运行时函数可产生不同可观察轨迹；同时 `fn loop() ~> Empty { loop() }` 在 `~>` 中良型却无纯终止证书。当前方案将 `~>` 与包含 `~>` 的对象隔离在纯核与立方运算之外；若未来希望 `~>` 参与 `Id`、`Path`、`coe` 或 `hcom`，须先为其建立不会破坏一致性的纯语义模型。

### 宿主 `Driver` 清理契约

[取消与零泄漏证明](Task/Cancellation.agda)以平台宿主严格遵守 `task.Driver` 协议为前提：`cancel` 在宿主已完成获取时必须返回 `CancelOutcome.AlreadyCompleted { reply }`，`submit_cleanup` 不得被宿主取消且必须返回应答。如何对具体平台实现审计或测试这项运行时契约，属于实现层与符合性套件的后续工作。

## 已通过纯度与结构化任务解决的历史分歧

早期针对内建代数作用草案（#53、#54、#55 旧版）发现的四项结构性分歧，已随 #54 移除内建代数作用／处理器／续延、#55 引入结构化 `Task`/`Bracket`/`Cleanup` 得到根本消除：

1. **纯函数内调用文件系统**：[稳定主语](../spec/conformance/cases/static/accept/refinement-stable-subject.sp)已改为显式传入能力记录 `os.FileRead` 并在 `~>` 中调用，不再要求纯函数隐式携带 `FileRead` 作用标签。
2. **处理臂在代入后重合**：移除内建 `effect`/`handle` 后不再存在动态按作用标签分派的处理臂重合问题。
3. **用擦除索引选择处理器**：移除内建处理器后，不再需要从被擦除的作用参数路由到运行时处理器。
4. **公开回调的应答义务如何传递**：[不可能性定理](Task/Cancellation.agda)表明普通请求树不足以区分可取消请求与必须执行的清理；新设计不再把清理隐藏在作用行里，而是通过 `Task.Bracket` 与不可中断 `Cleanup` 将清理义务显式结构化。
