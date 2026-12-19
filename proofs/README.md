# Spore 纯核心的一致性

[一致性定理](Consistency.agda)排除空上下文中空类型的闭项。证明相对于 Agda 的类型论成立。它无须假设模型存在、正规化、函数外延性或路径规则。

```agda
consistency : Tm ε Empty → ⊥
consistency t = refute t tt
```

`Empty` 是 Spore 核心里的类型，`⊥` 是模型中没有构造子的 Agda 数据类型。任给一个合法推导，健全性证明都把它解释成相应类型的元素。空上下文有环境 `tt`，所以一个闭的 `Empty` 项将产生 `⊥` 的元素。若上下文已经假设了 `Empty`，就无法提供这样的环境。

## 检查

在仓库根目录运行 `mise run test:proofs`，也可以使用 Agda 2.9.0 直接检查。

```sh
agda --safe --without-K --no-libraries --warning=error --ignore-interfaces --no-write-interfaces -i proofs proofs/Everything.agda
```

[入口](Everything.agda)一次检查全部模块。只复核一致性定理时可将最后一个参数换为 `proofs/Consistency.agda`。两种方式都只读 Agda 文件，使用内置模块，无需安装语法包、运行 Spore 编译器或检出 Lab。

## 定理覆盖的规则

- [语法与推导](Syntax.agda)同时定义上下文、类型、项、显式代入、类型转换与项的计算等式。`Tm Γ A` 的构造子就是赋型规则，错误的上下文或结果类型无法构造。变量使用最近的绑定和弱化，`lift` 在绑定下提升代入。
- [模型与健全性](Model.agda)按推导递归解释每条规则。`sound` 解释项，`conversion` 证明可转换的类型在模型中相等，`computation` 证明计算等式两侧的解释相等。转换所用的证据来自语法规则。
- [宇宙](../spec/semantics.md#s-universe)以 Agda 的层级参数表示。`U i` 位于后继层，依赖函数和依赖对取两层的上确界。`code` 和 `El` 显式区分类型和宇宙中的项。没有隐式累积或固定的层数上限。
- `Π A B` 对应[纯箭头](../spec/semantics.md#s-purity) `A -> B`（纯度为 `Pure`）。函数层级为 `i ⊔ j`，`Purity` 有独立的形成判断，不属于 `U i`。
- 片段包含依赖函数、依赖对、空类型、单位类型、自然数及[同一类型](../spec/semantics.md#s-id)。归纳动机可返回其他层的类型。`id-induction` 的动机同时绑定终点与证据，反身计算允许开放的动机和基例。没有从同一证明反射出定义相等的规则。
- [推导示例](Examples.agda)给出多态恒等函数、携带类型的依赖对、自然数归纳和同一证明上的运输。[一致性模块](Consistency.agda)还排除了零与一相等、空类型与单位类型相等的闭证明。

## 验证边界

定理量化上述构造子生成的推导。它不包含任意公设、全局定义、一般归纳声明、完整的定义相等、子类型、运行时 `~>` 计算和立方扩展，也未证明类型检查算法完备、强正规化或编译器正确。独立的[结构维度引理](CartesianFaces.agda)研究面公式的投影与代入，未参与一致性证明。`Path` 与 Kan 结构仍属于[待证明目标](../spec/proof-goals.md)。

核心应用 `app` 已给出实参。[隐式参数推断](../spec/semantics.md#s-implicit-parameter)中的解释归约与来源判断发生在构造核心项之前。运行时 `~>` 函数（包括发散递归、宿主 I/O 与 `Ref` 可变状态）与纯核心隔离，超出本定理的覆盖范围。

源码文法、标准库公开接口、JavaScript 归约和[符合性案例](../spec/conformance/README.md)分别由各自的检查处理。这里没有把 `.sp` 源码转换为 Agda，也不对标准库证明体或符合性案例给出类型检查结论。
