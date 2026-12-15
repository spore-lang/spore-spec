# 待决策的设计问题

本文只记录复现方式、分歧和影响，不修改规范、案例判定或预期结果。核对基线是主线 `4c14537`、#53 的 `4b81f0b`、#54 的 `7285056` 和 #55 的 `38fc5d0`。各草案按主题读取，重叠处分别按 #53 的小签名、#54 的来源传递、#55 的清理规则核对。

## 正文与案例

### 纯函数内调用文件系统

[稳定主语](../spec/conformance/cases/static/accept/refinement-stable-subject.sp)要求接受 `fn inspect() -> Int`。第一条绑定调用 `os.current_dir()`，其[契约](../spec/stdlib/os.sp)包含 `FileRead`。无处理器时，[作用检查](../spec/semantics.md#s-effects)要求在公开箭头保留该标签。先绑定结果可以防止依赖索引重放调用，不能消去调用本身的作用。

原型对原程序报告缺失作用。仅给 `inspect` 的结果箭头补上 `-[os.FileRead]->` 可独立测试稳定主语。待决定是否修改样例或另行定义宿主入口的隐式处理范围。

### 后继宇宙声明

[拒绝案例](../spec/conformance/cases/static/reject/declared-universe.sp)只含 `static@<u> Universe: Type@<u + 1> = Type@<u>;`。[宇宙形成](../spec/semantics.md#s-universe)恰好给出这一归属。非累积性禁止额外提升，无法推出这项声明错误。

原型接受这一归属。将目标改为同层或再升一层才触发层级不匹配。待决定这里是否另有独立的名称或声明限制，以及用哪个程序固定拒绝边界。

### 括号里的匿名条件列表

```spore
fn between(a: Int, b: Int, c: Int) -> Bool {
    if (a < b, b < c) { true } else { false }
}
```

[优先级示例](../spec/syntax.md#g-precedence)用这段条件表达合取。[文法](../spec/grammar/spore.ohm)的 `IfExpr` 仅在 `NamedCondition` 引用 `GroupedConditions`，按[控制主语规则](../spec/syntax.md#g-if-match-subject)，匿名写法读成一个元组主语。它没有默认模式，且在求值元组时会执行两次比较。替换为带作用的主语时，后者直接影响短路行为。

原型按文法分组。去掉括号或写成 `if h: (a < b, b < c)` 均可通过检查。待决定是否统一修改示例，或给匿名分组另定可与元组条件区分的语法。

### 普通 let 的模式可能失败

```spore
fn pick(flag: Bool) -> Int {
    let Bool.True {} = flag;
    1
}
```

[模式文法](../spec/syntax.md)允许带初值的解构，但尚未给普通 `let` 指定匹配失败时的行为。上例对 `false` 没有结果。若失败可以中止，就需要给纯函数的类型、作用和已登记清理规定相应行为。

当前原型沿用单臂匹配的覆盖证明。元组、单构造子及有证据排除剩余输入的模式可以通过，主语只求值一次。上例会报告覆盖不足。待决定用何种规则限制解构，以及失败是否必须显式给出分支。

### 非内置模块的纯原生实现

[操作系统库](../spec/stdlib/os.sp)以无体函数声明私有的 `encode_utf8`。按[定义完整性](../spec/semantics.md#s-definition-completeness)，它需要实现。按[原语规则](../spec/semantics.md#s-primitive)，这里也不能随意增加原语。这个缺口已经列入[待定设计](../spec/open-questions.md)。

原型只给内嵌的标准库保留一个按来源、模块、可见性和完整签名检查的入口。用户同名声明不会取得这个实现。字节范围证明仅覆盖编码器交出的每个字节，不能为整个外部编码器的正确性作证。待决定把接口放到内置模块、补充字符串消去，或定义可审计的纯原生接口。

## 代入与运行时

### 处理臂在代入后重合

```spore
effect Read[n: Int] { fn get() -> Int; }
fn choose[a: Int, b: Int]() -> Int {
    handle Read[b].get() {
        Read[a].get() => resume => resume(1),
        Read[b].get() => resume => resume(2)
    }
}
static separate = choose[3, 4]();
static together = choose[3, 1 + 2]();
```

按[作用标签的相等规则](../spec/semantics.md#s-effects)，在定义处没有 `a ≡ b` 的推导。第一次调用可唯一选到第二臂。第二次调用的两个标签定义相等，若按文本优先级会得到 1，若保留操作在定义处选中的臂会得到 2。#54 对抽象集合来源的处理没有指定两个显式实例合并后如何处理同一操作。

原型在声明阶段拒绝已重合的臂，也会在能追踪到的实例化上报告重合。开放导出或未知回调没有保证能看到所有调用。待决定是要求在定义处证明两个标签不可能相等，保留定义处的分派证据，还是对每个特化实例重新检查。这会影响独立编译。[分派模型](Effects/Dispatch.agda)的 `Collision` 给出了代入前标签不同、代入后请求无法区分的见证。

### 用擦除的索引选择处理器

```spore
effect Read[n: Int] { fn get() -> Int; }
fn fetch[erased n: Int]() -[Read[n]]-> Int { Read[n].get() }
```

草案 #53 将形成实参与每次操作输入分开。[擦除承诺](../spec/semantics.md#s-erased-parameter)禁止在运行时读 n。如果调用处同时安装 `Read[1]` 和 `Read[2]`，选择不同处理器会改变观察结果。静态索引可参与类型形成与运行时能否取得对应处理器，需要分别规定。

原型拒绝必须直接读取已擦除绑定的分派。在普通参数携带可静态区分的记录时保留调用处的索引表达式，求值后的记录仍省去擦除字段。待明确能否在调用处供应独立的路由证据，特别是处理器通过高阶函数传递、索引来自先前的动态应答时，如何证明这项证据不泄露擦除载荷。

### 公开回调的应答义务如何传递

```spore
effect Flush { fn run() -> Unit; }
fn ordinary() -[Flush]-> Int { Flush.run(); 1 }
fn guarded() -[Flush]-> Int { defer Flush.run(); 1 }
fn adapt(f: () -[Flush]-> Int) -> Int { handle f() {Flush.run() => _ => 0} }
static main = adapt(ordinary);
```

`ordinary` 和 `guarded` 的可见类型相同。如果处理器总是应答，两者连请求次序和结果也相同。上面的 `adapt(ordinary)` 可以中止，结果为 0。只把实参换成 `guarded` 就会丢弃尚未完成的清理。将处理臂改成 `k => k(())` 后两者都返回 1。

草案 #55 允许传递清理义务或保守覆盖可能的请求，尚无独立编译时的具体表示。原型对已知的私有调用检查传入的实现，将 `adapt` 改成 `pub fn` 后即使示例只传 `ordinary` 也会保守拒绝。[应答反例](Effects/Protocol.agda)的 `Interface.insufficient` 证明，去掉清理标记后，连完整的普通请求树都不足以同时保留第一种调用并排除第二种。

待决定对外接口是否携带按来源区分的应答义务、回调位置能否要求没有清理请求，以及独立替换一个实现时哪些调用者需要重检。对释放对象的所有权还需要单独规定。

## 递归数据

### 负出现能绕开直接调用图

```spore
type Bad { pub field run: Bad -> Empty; }
fn apply(x: Bad) -> Empty { x.run(x) }
static impossible: Empty = apply(Bad { run: apply });
```

若把含负出现的记录当成普通构造类型，只看具名函数体内的直接调用，`apply` 没有显式递归边。把自身装入字段后调用却无穷展开。证明系统若认可这个纯全入口便可得到空类型的闭项。[负出现反例](Data/Positivity.agda)用假定的构造和投影接口导出矛盾。规范保留了一般严格正性算法的选择。

原型追踪别名、参数嵌套、分支和互递归路径，保守拒绝经过函数输入的递归出现，包括双重逆变。待决定严格正性所涵盖的类型形成式、允许的嵌套族，以及用户提供良基表示时的核验界面。
