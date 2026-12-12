# 待定设计边界

这里记录仍会改变语言写法、程序含义或模块装配的选择。已经选定的规则按[规范入口](README.md)查找，推导与验证义务见[证明系统目标](proof-goals.md)。

## 类型族与结构字段的对应

`Option` 的 `obj` 已有对应要求。对任意用户契约，仍需选择怎样指定这个投影、传入载体参数或提供显式对应证据。仅凭字段名 `obj` 无法确定类型族的含义。[S-family-obj](semantics.md#s-family-obj)

## 普通具名值的归属补全

对 `static x: C = C { ... };` 补全另一契约 D 时，哪些既有字段可满足 D？补全附着于值还是绑定？这将决定别名与函数传递后还能访问哪些成员。类型项与类型族的既有做法见 [S-membership-completion](semantics.md#s-membership-completion)。

## 泛型推断的接受边界

调用处可省略隐式参数或按位置补传。待确定的是整条应用链如何收集约束、插入实参并求解，以及是否提供命名补传 `f[A = T]` 或交错参数组。可以用 `F.obj(?A)` 与 `F.obj(A)` 检验推断边界。若 `obj` 展开为常值且没有其他约束，调用方须补传 A。[S-generic-inference](semantics.md#s-generic-inference)

## 示例的模块依赖

跨包引用仍需确定包名、清单如何声明依赖，以及怎样从入口找到特定版本的模块。实现装配时，列表字面量和库源码需要引用同一份标准 `List`，CLI 与应用也需要共享 `os.Path` 的身份。模块内查找和再导出见 [S-container-scope](semantics.md#s-container-scope)，现有模块见[标准库规约](stdlib/README.md)。

## 单宇宙与 Path

尚待选择的是证据与辅助参数的擦除标注，以及 elaborator 如何传播 `UniqueId`／`UniquePath` 证据。擦除需要说明哪些位置允许省略值并保持可观察行为。第二阶段完成后，非预加载模块 `cubical` 将整体迁回 `builtin` 并以立方 `Id` 与 `funext` 定理替换第一阶段的声明与公设。当前的宇宙形成、同一类型和路径规则见 [S-universe](semantics.md#s-universe)、[S-id](semantics.md#s-id) 和 [S-path](semantics.md#s-path)。

## 完整立方计算

Cartesian-Minimal 已选定维度和 Kan 运算。`Pi`、`Sigma`、名义记录、归纳类型、`W`、`Id`、`Path` 与 `Type@<u>` 上还需逐项给出计算规则。其中 `cubical.path_to_id` 需要沿路径运输具备 Kan 结构的 `Id` 族；为带面信息的立方 `Id` 提供满足 η 的原语提升 `ap_id`，还可将 `Id` 变型从第一阶段的命题级复合升级为定义级复合。已有的端点与代入方程见[结构维度](dimensions.md#d-dimension)，保赋型与 Canonicity 的验证义务见[证明系统目标](proof-goals.md#结构维度的后续验证)。

## 字面量扩展与解码

数字后缀、字符串前缀和转义的拼写已由文法识别。它们如何解析名字、选择类型与解释，以及普通字符串接受哪些转义、在哪个阶段诊断未知拼写，仍需用具体案例确定。[G-literals](syntax.md#g-literals)

## 模式、条件与覆盖

- 普通 `let` 解构如何复用逐处绑定与精化模式？重复绑定、已有值比较和字段简写分别应如何检查？[G-patterns](syntax.md#g-patterns)、[S-refinement-pattern](semantics.md#s-refinement-pattern)
- 带臂匹配是否接受附加条件，条件失败后怎样继续匹配，又如何判定覆盖或诊断完全不可达的臂？既有的源码顺序和穷尽要求见 [S-match](semantics.md#s-match)。
- 对有限封闭类型的单条件，是否向 `else` 提供否定证据？是否需要为多参数前置条件提供独立证据类型的简写？当前成功臂的证据来源见 [S-refinement-intro](semantics.md#s-refinement-intro)。

## 循环与提前退出

`guard` 的失败分支应退出哪个目标？`assert` 在不同构建模式下怎样报告失败？还需定义 `return`、`break` 和 `continue` 的作用域。

对于 `while P = e`，需要规定每轮检查和成功绑定的范围。`for P in values` 可要求模式一定成功，也可允许跳过失配元素。其选择影响迭代协议、循环体、结果和累积状态。可能无限的循环如何与证明所需的终止性共存，也是待决边界。

## 状态、字段默认值与计算属性

- 语言如何区分不可变值、局部受控状态和共享可变引用？涉及依赖字段时，更新须说明别名与证据的有效期。
- 依赖字段类型下，默认项及其证据在哪个环境中检查？默认计算的纯性、顺序、次数、共享和失败如何规定？现有字段初始化约束见 [S-member-defaults](semantics.md#s-member-defaults)。
- 选择派生成员时，如何核验相互依赖的定义都能终止？一般效果系统如何表示取得函数值后再调用它的效果？[S-member-specialization](semantics.md#s-member-specialization)、[D-record](semantics.md#d-record)
