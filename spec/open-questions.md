# 待定设计边界

这里记录仍会改变语言写法、程序含义或模块装配的选择。已经选定的规则按[规范入口](README.md)查找，推导与验证义务见[证明系统目标](proof-goals.md)。

## 类型族与结构字段的对应

`Option.monad.obj(X)` 在具名结构的定义中给出 `Option[X]`。对任意用户契约，仍需选择怎样指定这个投影、传入载体参数或提供显式对应证据。仅凭字段名 `obj` 无法确定类型族的含义。[S-family-obj](semantics.md#s-family-obj)

## 泛型推断的接受边界

[隐式输入](semantics.md#s-implicit-parameter)确定无推断来源时在声明处警告，[应用时](semantics.md#s-generic-inference)允许按位置补传，省略的参数须有唯一解。若 `F.obj(A)` 恒等于 `Int`，归约后这一位置不再提供 A 的约束。待细化的是如何判定高阶模式与依赖投影在归约后能提供哪些约束，如何在整条应用链中收集并求解，以及是否提供命名补传 `f[A = T]` 或交错参数组。

## 重载集的扩展边界

[封闭重载集](semantics.md#s-overload)已支持直接调用和运算符目标。是否允许显式选出某项作为函数值，以及选出时何时求值带作用的目标表达式，仍需决定。支持同一显式参数组内的依赖输入、将重载集用于 `as fn` 也需要各自的检查规则。当前通过具体函数或 lambda 传递回调。

## 示例的模块依赖

跨包引用仍需确定包名、清单如何声明依赖，以及怎样从入口找到特定版本的模块。实现装配时，列表字面量和库源码需要引用同一份标准 `List`，CLI 与应用也需要共享 `os.Path` 的身份。模块内查找和再导出见 [S-container-scope](semantics.md#s-container-scope)，现有模块见[标准库规约](stdlib/README.md)。

## 证明与 Path

[自动擦除](semantics.md#s-erasure)按实现分析。未知回调按[显式承诺](semantics.md#s-erased-parameter)省去相应输入，其余输入保守保留。按具体回调特化属于可选优化。仍需决定 elaborator 如何传播 `UniqueId`／`UniquePath` 证据，以及哪些特定运输能在保持行为的证明下省去输入。当前的宇宙形成、同一类型和路径规则见 [S-universe](semantics.md#s-universe)、[S-id](semantics.md#s-id) 和 [S-path](semantics.md#s-path)。

## 完整立方计算

Cartesian-Minimal 已选定维度和 Kan 运算。`Pi`、`Sigma`、名义记录、归纳类型、`W`、`Id`、`Path` 与 `Type@<u>` 上还需逐项给出计算规则。`builtin.path_to_id` 要求能沿路径运输 `Id` 族，同时保持 `Id.inductor` 的反身定义归约。是否引入满足 η 的原语提升 `ap_id`，让 `Id` 变型具有定义级复合，仍待决定。已有的端点与代入方程见[结构维度](dimensions.md#d-dimension)，保赋型与 Canonicity 的验证义务见[证明系统目标](proof-goals.md#结构维度的后续验证)。

## 字面量扩展与解码

数字后缀、字符串前缀和转义的拼写已由文法识别。它们如何解析名字、选择类型与解释，以及普通字符串接受哪些转义、在哪个阶段诊断未知拼写，仍需用具体案例确定。[G-literals](syntax.md#g-literals)

## 模式、条件与覆盖

- 普通 `let` 解构如何复用逐处绑定与精化模式？重复绑定、已有值比较和字段简写分别应如何检查？[G-patterns](syntax.md#g-patterns)、[S-refinement-pattern](semantics.md#s-refinement-pattern)
- 带臂匹配是否接受附加条件，条件失败后怎样继续匹配，又如何判定覆盖或诊断完全不可达的臂？既有的源码顺序和穷尽要求见 [S-match](semantics.md#s-match)。

## 循环与提前退出

`guard` 的失败分支应退出哪个目标？若加入 `assert`，如何表达静态证明义务或显式错误值？任何构建模式都须满足 [S-safety](semantics.md#s-safety)。还需定义 `return`、`break` 和 `continue` 的作用域。

对于 `while P = e`，需要规定每轮检查和成功绑定的范围。`for P in values` 可要求模式一定成功，也可允许跳过失配元素。其选择影响迭代协议、循环体、结果和累积状态。未证终止的循环须遵守 [S-termination](semantics.md#s-termination)。循环不变式与度量的具体写法仍待定。

## 状态、字段默认值与计算属性

- 语言如何区分不可变值、局部受控状态和共享可变引用？涉及依赖字段时，更新须说明别名与证据的有效期。
- 依赖字段类型下，默认项及其证据在哪个环境中检查？默认计算的纯性、顺序、次数和共享如何规定？现有字段初始化约束见 [S-member-defaults](semantics.md#s-member-defaults)。
- 一般良基关系与递减证据如何显式传入？跨模块的递归组如何复用已核验证据？[S-termination](semantics.md#s-termination)、[S-member-specialization](semantics.md#s-member-specialization)、[D-record](semantics.md#d-record)
