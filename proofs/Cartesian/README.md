# 单一 Type 中的依赖运行时箭头

**模型结论。** 在下述宇宙的每一层，对任意参数类型 `A` 和任意依赖返回族 `B` 都能构造 `(x : A) ~> B(x)`。它与纯依赖积处于同一层级。沿填充坐标，输入和返回族的局部数据都可以变化。参数限制可以合并已有输入或产生新输入。填充、代入和应用不需要由调用者提供逆映射、参数生成元、结果的集合性或额外的函数表示。

这里有一个关键区别。[开放项](OpenTerms.agda)用局部面上的项及其接合证据描述边界。[Uniform.Tube](Uniform.agda) 还允许直接从外部逐次给出比较路径。这些路径可能彼此矛盾。

| 输入 | 可以得到的结论 | 入口 |
| --- | --- | --- |
| 开放上下文中的起点、侧面及交集相容数据 | 构造整条填充，代入后独立重算，在新面和对角线上计算 | [OpenProducts.Active](OpenProducts.agda) |
| 外部盒子，投到共享部分的比较满足四条相容律 | 得到原盒子的 `Filler`，保留指定的对齐方式 | [PointedKan.Cubes.For.Fill](PointedKan.agda) |
| 只给出外部盒子的逐次比较 | 可填充当且仅当边界能统一到同一个共享值。宇宙和 `Unit ~> Type` 都有不满足条件的盒子 | [Bundle](Bundle.agda)、[RawBoundary](RawBoundary.agda) |

[从侧面语法到内核计算](#从侧面语法到内核计算)逐条对照 Spore 的实现。[适用范围](#适用范围)列出从这些定理到现行内核规则还缺的证明。复查命令是仓库根目录的 `mise run test:proofs`。[Cubical.Diagrams](../Cubical/Diagrams.agda) 汇总依赖并在含单价性的元理论中检查实例。下文用 `≡` 写 Agda 的相等类型，用 `Path` 和 `Id` 指模型中解释的两个构造。Agda 证明的等式不会自动成为 Spore 的定义归约。

## 同一层级如何容纳运行时箭头

给定读数索引 J，[Pointed.Type](Pointed.agda) 的代码由共享类型 Z 和每个读数上的局部数据 H 组成。一个完整值要提供一个 z 和它在全部读数上的局部值。

```text
Pointed i   = (X : Set i, d : X, k : X → X, k d ≡ d)
Type J i    = (Z : Set i, H : J → Z → Pointed i)
El (Z, H)   = (z : Z, u : (α : J) → carrier(H α z))
El (U J i)  = Type J i
```

d 是已给定 z 之后的默认局部值。即使每个 H 都有默认值，也不能由此得到 Z 的元素。取 Z 为空类型就能解释空类型。k 决定固定载体上既无侧面也不在对角线时的操作，必须保持 d。宇宙的 k 保留已有读数，函数的 k 可以重置到默认读数。`U J i` 在上一层，层级不累积。

`Family A j` 是从 A 到这个宇宙的映射。共享返回类型可以依赖共享输入 x，局部返回类型可以再依赖索引 α、局部输入 u 和实际返回值 b。以下省去各处的 `carrier` 投影。`s` 是一棵完整的控制树，`Leaf s` 只列举真的到达返回节点的位置。

```text
纯函数的共享值           f : (x : Z) → B x
纯函数在 α 的局部值      (x : Z) → (u : H α x) → K α x u (f x)

运行时函数的共享值       g : (x : Z) → (s : Tree, c : Leaf s → B x)
运行时函数在 α 的局部值  (x : Z) → (u : H α x) →
                        (l : Leaf (g x).s) → K α x u ((g x).c l)
```

[Leaves.Control.Colour](Leaves.agda) 证明 `Program X ≃ (s : Tree, Leaf s → X)`。从首次可见的深度提取每个返回位置，重建时逐层恢复观察和截短路径。`Program` 采用原来的 [Runtime.Trace](RuntimeArrow.agda)，可静默、发请求、按依赖回复继续，也可无限运行。固定小协议 S，命令类型为集合。回复类型和 X 可以有高阶路径，X 在一次计算的所有观察深度上固定。

[ProbeArrow.Interpretation.Product.Given.representation](ProbeArrow.agda) 把实参处的共享值和全部局部数据组装成一个返回完整值的程序，两个方向都可还原。[OpenProducts.Scope.Runtime](OpenProducts.agda) 在任意项上下文中给出抽象、应用及其模型等式。`PointedKan.Cubes.Program` 证明分类、解码、限制和代入，箭头的结果层级是 `i ⊔ j`。

### 一个没有原像的实参

[Changing](Changing.agda) 使用一个额外名字。新实参在读数仍保留自由名字时回答 `true`，代入端点后回答 `false`。旧环境没有这个名字，弱化任何旧实参都无法得到这张表。若把新名字固定到 0，这张表又与始终回答 `false` 的表合并。

[ChangingProgram.For.Run](ChangingProgram.agda) 使用相同参数和返回纤维，将一个闭包从 1 运到 0 后实际调用。共享输入还携带一个小类型 X。第一位为真时，第一层观察返回 X，新实参上 X 为 `Bool`。为假时，返回类型为 `(T : Set) → T`，无法给出返回值，程序始终静默。[Cubical.Palette.New](../Cubical/Palette.agda) 同时验证新实参的返回类型并非集合，且箭头还能作为下一层箭头的参数。

### 旧模型中的高阶纯类型如何嵌入

旧模型的一个类型族 F 在可缩的参数立方体上变化，值是整个立方体上的[依赖截面](FamilySpace.agda)。[Embedding](Embedding.agda) 在选定位置 a 保存完整的 F(a)，每条局部读数先取单元类型。读回时沿 F 把它运到当前估值。证明允许更一般的编码，只要求共享部分与 F(a) 同构且每个局部读数类型可缩。F(a) 本身可以有任意高阶路径。

- `AtPoint.rep` 比较各立方体上的值并与限制交换。`Higher` 保留任意阶的相等。旧表示的每个盒子都能在这里填，`recovers` 证明重新计算后读回原填充值。反过来，`Box.preserves` 对新表示的任意填充成立，故也适用于按指定比较路径得到的填充。
- `Across` 允许旧参考点和新参考点独立选取。把名字代成端点时，旧参考点未必变成新参考点。`code-path` 明确给出这段代码比较，`commute`、`stable` 和 `new-wall` 分别比较读取、独立重算和刚生效的侧面。
- [EmbeddedProducts](EmbeddedProducts.agda) 证明这种表示对依赖对、纯依赖积和运行时箭头封闭。共享参数可以已经换过表示。用等价纤维的收缩证明换回参数后的应用律。[EmbeddedApplication](EmbeddedApplication.agda) 把新模型实际调用返回的程序映射到旧模型的结果族，沿实参在依赖对中的整条路径运输。`filled` 和 `recovered` 从两边的盒子出发比较调用后的完整程序。
- 只保存某个参考点的代码会丢掉类型族沿路径的作用。[EmbeddedPath](EmbeddedPath.agda) 把终点处的代码运输作为接合数据保留，验证路径分类、`coe` 和经 `Path.to_id` 的运输。[Cubical.Embedded](../Cubical/Embedded.agda) 重用旧模型中同一个布尔盒子。取反线将 `true` 运到 `false`，常值线保持 `true`。虽然两端代码相同，这两条宇宙路径仍然不同。

这个结果针对上述截面模型。它给出映射和填充值的等式，没有将全部外部限制图都化为可缩参数空间，也没有要求任意两份填充的证明记录相等。

## 填充与相干性

### 开放项怎样得到整条填充

记 `Dim V` 为两个端点和 V 中的变量，V 有可判定的相等性。在名字环境 X 下，读数 `α : X → Dim V` 可以任意重复或忽略名字。给填充坐标再加一个 `t : Dim V`，得到 [Axis.Display.Place](Axis.agda) 的索引。限制通过复合读数实现。所有读数共用一个 z，局部数据逐行重新取值。这使多次限制从表示本身获得一致的复合。

[OpenBox](OpenBox.agda) 的一面包含整条局部线和它在起点接合到初值的等式。接合允许改变共享值的代表元，交集比较连同接合路径一起进行。在开放上下文 Γ 的每个读数和每个局部赋值上，算法按下列顺序取值。

1. 有活动侧面时，用接合路径把该侧面的值对齐到起点的共享值。
2. 没有活动侧面且目标等于起点时，返回起点值。
3. 其余情形下，依赖填充使用目标处的默认局部值。固定载体的 `hcom` 对起点读数应用 k。

[PointedComposition](PointedComposition.agda) 验证由 `coe` 和 `hcom` 导出的 `com` 与上面的依赖填充一致。第三步只用到 `k d ≡ d`。所以不能普遍把固定载体的 `hcom` 与该载体上由空侧面得到的 `coe` 等同。

[OpenTerms.Change](OpenTerms.agda) 可同时改变名字、上下文和项。`Recompute.stable` 比较两次独立构造的整个填充。`initial`、`new-wall` 验证代入后才发生的退化。`Side.Single.fresh` 恢复整条新激活的侧面项。[RealizeTerms](RealizeTerms.agda) 将给定环境下的边界送入外部立方体，`preserves` 证明在任意世界和坐标上，两种填充取值相等。

[ApplyFill.Domain.Runtime](ApplyFill.agda) 在任意目标实参 x 上比较两种次序。可以先填闭包再调用，也可以从目标反向填出实参线，沿实参线正向填返回程序，再用起点律把结果类型校正到 x。`application` 比较完整记录，`observe` 在任意深度比较有限观察。

### 固定类型上能否直接合成

[FixedTerms](FixedTerms.agda) 把 `hcom` 定义在任意依赖上下文上，载体只沿填充坐标固定。`Recompute.stable` 比较代入前后独立计算的整条填充。`project` 在指定的目标维度取值，`diagonal` 和 `new-wall` 允许起点等于目标或侧面生效这件事只在代入后成立。`entire` 恢复整条生效的侧面。上面的依赖填充和这里的固定类型填充使用相同的接合数据。

对固定读数上的初值 u，`hcom` 与常值族的 `com` 在**所有盒子**上给出相同结果，当且仅当 `k u ≡ d`。有侧面或在对角线上时，两者本来就相同。必要性只要取从 0 到 1、没有侧面的盒子。[FixedApplication.Universe](FixedApplication.agda) 给出反例。宇宙中 `hcom` 保留以 `Bool` 为局部载体的代码，`com` 可以把局部载体重置成只有一个元素的类型。

运行时箭头和受保护结果都满足上述条件。给定固定的实参 x，[FixedApplication.Given](FixedApplication.agda) 将应用移入整个盒子，保留所有接合路径。下式右侧的合成作用于受保护计算，记作 `T`。构造这条等式无需执行程序。

```text
call (hcom (A ~> B) (r → s) f walls) x
  ≡ hcom (T (B x)) (r → s) (call f x) (λ t p → call (walls t p) x)
```

`Instance.With.apply-after` 允许先代入维度，再选任意环境和其中的一个实参。即使这个实参不来自旧环境，也不必把它延拓成全部环境上的项。等式比较完整程序，包含所有观察深度间的截短路径。

### 外部盒子缺什么

[Bundle.Sum.Boundary.Common](Bundle.agda) 只询问给定边界能否用一个 z 和该纤维中的相容边界表示，不向调用者索取内部填充值。对本模型的纤维，`necessary` 从任意填充导出 `Common`，`solve` 反向构造填充。

已有指定比较路径时，[Cocycle.Boundary.Coherent](Cocycle.agda) 给出一组充分条件。它只检查投到共享类型的路径。起点和侧面的限制分别保持复合，侧面接合与限制交换，同一读数上两支的比较与恒等限制相符。`PointedKan.Cubes.For.Fill.from-paths` 由此产生填充，`aligned` 保留指定对齐。[ReindexBundle](ReindexBundle.agda) 和 [Axis](Axis.agda) 比较换基后的独立重算。某一组指定比较不相容，并不自动排除改用另一组比较。

[RawBoundary](RawBoundary.agda) 给出更强的失败。起点的共享类型为 `Bool`，局部对两个布尔值一视同仁。侧面标记其中一个布尔值。沿取反自环，起点不变，标记却从 `true` 移到 `false`。在[四条边](FourEdges.agda)上逐次给出合法的比较，若整盒可填，沿两条路线到达同一角会迫使两种标记相等。在 `false` 处，一种标记只有一个元素，另一种有两个可区分的元素，矛盾。

[Cubical.Palette.AtType](../Cubical/Palette.agda) 在同一模型的 `U` 和 `Unit ~> U` 上实例化这个盒子，直接证明 `¬ Filler`、`¬ Common` 和 `¬ Coherent`。箭头例子只取一棵已知立即返回的树上的特定位置。这个反例排除了本模型中为所有裸 `Tube` 统一给出 `Uniform.Kan`，也解释了为何源自开放项的盒子需要单独论证。它没有排除其他宇宙表示。

### 哪些类型的裸盒子全部可填

[Monodromy](Monodromy.agda) 对 `Pointed.Type` 给出精确判据。选定共享值 z，沿任意自环 `p : z ≡ z` 运输局部读数。默认值总是固定的，因为它在整个共享类型上是一个截面。其余读数未必固定。

| 条件 | 与所有名字代入、所有填充方向上的裸盒子可填的关系 |
| --- | --- |
| 每条自环固定每个能在实际立方体上出现的读数 | 充要条件。`AtType.necessary` 和 `AtType.Given.sufficient` |
| 每条自环固定每个局部读数 | 总是充分。当探测变量集 V 有限，或另有所有读数均可实现的证明时，也必要 |
| 每个局部读数类型可缩 | 充分。上面的高阶嵌入属于这一类 |

这里的运输沿共享类型中的相等进行，和沿维度执行 `coe` 是两个操作。`All` 量化任意名字代入后整条线的 `Kan`。从判据构造的选择还带有独立重算和新侧面定理。任意给定的一组填充选择未必就是这个选择。

### 检查单个函数类型能否替代检查返回族

[Slice.Products](Slice.agda) 先固定协议。若每个局部实参上，返回类型的共享自环都固定所有局部返回读数，纯依赖积与运行时箭头在任意参数映射和名字代入之后都满足 `All`。这个充分性证明不需要参数类型本身满足 `All`。

当探测变量集 V 有限，`Test` 证明下列四个条件可相互推导。参数类型可以有高阶路径，环境名字的数量不受限制。

- `Displayed` 是上面的逐个返回读数条件。
- `TestResult` 要求在探测立方体上代入每个实际实参后，返回类型满足 `All`。
- `Pure` 对这些返回类型检查从 `Unit` 出发的纯函数。
- `Protected` 对它们检查从 `Unit` 出发的运行时函数。一棵立即返回的树足以恢复判据。

若允许换成一个很小的参数域，就能对任意有可判定相等性的 V 做精确的检查。[LocalTest.Inspect](LocalTest.agda) 对每个索引 α 取只有一个共享值的参数类型。它在 β 处的局部输入为

```text
spot α β = Unit ⊎ (α ≡ β)
```

左支总能用，右支只在有证据表明当前位置是 α 时使用。`admissible` 证明这个测试域本身满足 `All`。选定 x 和它在 α 处的任意局部输入 u。左支给参数族的默认输入，右支沿证据给出 u。要测试一个返回读数 v，同样在左支给默认读数、在右支给 v。于是在 α 处用 `inr refl` 调用就会读回 v。运行时测试只使用立即返回的那棵树和它的返回位置。

`Inspect.Test` 由此证明 `Displayed`、所有上述纯测试通过、所有上述受保护测试通过三者等价。结合 `Slice.Products.Substitute.Along`，它们也等价于任意参数映射和名字代入后相应的函数类型都满足 `All`。不需要判断两张读数表是否相等。此处用到的是改变参数域的能力，不能由此删掉前一个仅测试普通实参的定理中的有限性前提。

只在原来的整个参数域上检查函数会漏掉情况。[Sections](Sections.agda) 取任意小类型 X 为参数，返回一个可选的 X 元素和一个小类型 Y。总可以不选元素并返回 `Bool`。若 X 为布尔类型，任何对所有 X 一致定义的函数都不能选出其中一个元素，否则它必须被取反固定。运行时函数的每个实际返回位置也有这个限制，因为控制树是集合。于是两个函数类型都能填任意裸盒子。

单独固定 `X = Bool` 就能选出 `true`。这个分支的局部读数可以标记 Y 中的元素。再取 `Y = Bool`，取反自环移动了标记。`at-bool-pure` 和 `at-bool-protected` 证明两种特化后的函数类型都无法通过裸盒子检查。[Cubical.Palette.Slice](../Cubical/Palette.agda) 用真实的取反路径实例化。这里改变了参数域，只对维度名字做代入并不会把一个全域函数变成可任意指定的单点函数。

## 相等、Glue 和单价性

[PointedEquality](PointedEquality.agda) 在同一层给出 `Id` 与 `Path`。二者都在共享部分比较 `fst a ≡ fst b`，局部数据的用途不同。

- `Id` 在反身构造子上保留原来的读数。`Based.Induction` 允许动机依赖证明本身，反身处的 `beta` 用 `refl` 证明。
- `Path` 给出每个内部坐标处的读数。[PointedEdges.Edges.classify](PointedEdges.agda) 在一张有新鲜名字的表连同两端接合证明，与整个 `Path` 值之间建立同构。`Lines.Function.pointwise` 给出纯依赖积的路径外延性。路径归纳在反身处的计算律及两种相等间的往返律用模型内部的路径表达。

需要分别核对两种单价性陈述。

1. 对代码的 Agda 相等，[Cubical.PointedUniverse.Local](../Cubical/PointedUniverse.agda) 要求共享部分等价，并对每个局部等价比较被运输的默认值、操作及其固定点证明。
2. 对模型内部的 `Path`，[PointedEquiv.Internal](PointedEquiv.agda) 用依赖对、纯依赖积和路径解释纤维、可缩性及等价。`Types.Given.univalent` 给出从类型路径到等价的映射本身是等价的内部证明。[Cubical.InternalUnivalence](../Cubical/InternalUnivalence.agda) 用元理论的单价性实例化所需的共享部分。[CoeEquiv](CoeEquiv.agda) 从实际 `coe` 及运输来的等价证据构造这个映射，连证据一起核对。

第二种等价无需局部函数可逆。以 `Cubical.InternalUnivalence.Flip` 为例，一个值有一个共享布尔位和一个局部布尔位。函数对共享位取反，把两个局部输入都送到 `true`。沿等价构造的类型路径运输时，共享位从 `true` 变成 `false`，局部位却可取默认的 `false`。运输和直接应用之间确有内部路径。`different` 证明不能把这个结论加强为两条完整记录的 Agda 相等。

### 逐项检查粘合的计算

[GlueTerms](GlueTerms.agda) 对每个活动读数保留整个局部子句，包括等价证明。利用共享等价统一共享类型后，局部粘合只需正向应用。构造给出面方程、引入与消去、β、η 以及换基后的比较。

| [规范](../../spec/glue.md)中要验证的操作 | 证明如何处理边界 |
| --- | --- |
| 固定粘合类型上的合成 | [GlueFixed](GlueFixed.agda) 给基底增加局部合成经正向映射得到的侧面，同时保留原侧面 |
| 沿变化的粘合类型转换 | [GlueCoe](GlueCoe.agda) 检查新鲜名字上的全面条件，保留起止相同的分支。[GlueCorrection](GlueCorrection.agda) 用可缩纤维延拓目标，再反向合成以满足引入条件 |
| 宇宙合成 | [UniverseComposition](UniverseComposition.agda) 从目标沿侧面转回起点，在对角线上用恒等等价，验证交集并比较粘合结果与宇宙上的 `hcom` |
| 等价转为路径 | [GluePath](GluePath.agda) 实际构造粘合线。`AtEquiv.classifies` 比较整条路径，`RunGlue.computes` 给出运输律。[PointedTransport](PointedTransport.agda) 还验证经 `Path.to_id` 和同一类型消去的版本 |

上述模型用 `Glue` 解释宇宙合成，没有独立的 `fhcom` 代码。这里用到元理论的单价性来整理共享等价，并未从 Spore 的合成规则单独推出单价性。

## 执行与纯度隔离

### 从闭包到执行

[Sequencing](Sequencing.agda) 定义立即返回、静默一步、按回复继续的请求和顺序执行，证明左右单位律、结合律及与有限任务树的兼容性。对依赖调用，先执行参数计算只得到一次 x，后续调用必须使用这个 x。[Grafting](Grafting.agda) 先接控制树，再在每个新返回位置读出两段计算中对应的位置。[ProtectedTerms](ProtectedTerms.agda) 把两次读数配成依赖对，将 `(x , b)` 留在保护内。`sequence` 比较这样得到的程序和按顺序实际执行的程序。

[ProgramFill](ProgramFill.agda) 检查立即返回、顺序执行、把纯函数提升为运行时函数、保存依赖结果这四种操作与开放填充的交换律。[Graded](Graded.agda) 用原来的 [Purity.Lattice](../Purity/Lattice.agda) 表示纯度。`Chain.sequence` 覆盖参数计算与调用的四种纯度组合，结果纯度取两者的并。两个步骤都纯时，得到普通依赖对。

[CallOrder](CallOrder.agda) 进一步处理求出被调用者本身也要执行计算的情形。若求被调用者、求实参、执行函数体的纯度分别为 p、q、t，`Call.call` 的纯度是 `p ∨ q ∨ t`。`Execution.computes` 按此顺序对程序做两次绑定。`Reindex.substitute` 验证八种组合下同时替换维度和项。

[OrderExample](OrderExample.agda) 用[单次请求](Command.agda)构造了实际的调用。先选择一个由布尔值 b 指定的函数，随后读取布尔实参 x，最后记录 x。若 x 为真，返回 b。若 x 为假，返回 `Unit` 的唯一值。`order` 比较完整程序，对所有回复都要求只读取一次，记录和结果中的索引相同。

```text
choose → b     fetch → x     log(x) → ()     return (x , answer(b, x))
```

[Unfold](Unfold.agda) 把一个程序同构地展开成返回、静默或请求的单步。给定状态机，`From.run` 给出完整程序，任何满足单步方程的函数都与它相等。这里只比较函数，不要求方程的证明唯一。[MachineTerms](MachineTerms.agda) 把能够在每条读数上更新状态的机器解释为开放闭包，证明代入及调用律。命令与控制流在各读数间共享。机器在局部更新中还保持默认值时，[MachineFill](MachineFill.agda) 证明从填好的初态运行等于先映射边界再填充。调用比较可用 [Purity.Partial](../Purity/Partial.agda) 中根据先前回复继续的有限观察来检验。

### 哪些观察者能看见差异

单独取出程序记录，元理论能检查它的第一步。为了说明纯上下文可用的信息，[Paired](Paired.agda) 在同一层级同时解释两次运行。共享值之间的关系可以含有高阶证据。纯依赖函数把相关输入送到相关输出。受保护计算之间总是相关，普通的布尔观察则要求两次答案相等。

- [RelatedEquiv](RelatedEquiv.agda) 和 [RelatedUnivalence](RelatedUnivalence.agda) 处理关系证据本身随等价的变化。[PairedEquality](PairedEquality.agda)、[PairedFunction](PairedFunction.agda) 和 [PairedUnivalence](PairedUnivalence.agda) 给出两次运行中的归纳、纯函数外延、单价性和运输。
- [PairedGlue](PairedGlue.agda) 在带关系的局部系统上重新粘合，并比较换基后的结果。[PairedEdges](PairedEdges.agda) 和 [PairedPath](PairedPath.agda) 验证整条粘合线连同两端关系的分类。`Isolation.For.After` 允许先运输再观察。

取两个 `Unit ~> Bool` 闭包，一个立即返回 `true`，另一个立即返回 `false`。执行时第一层观察就能区分。对任何保持上述关系的纯观察者，[Isolation.For.Observe.blind](Isolation.agda) 却给出相同答案。`Boolean` 因此排除能读回所有立即返回值的 `force`、撤销纯函数提升的降级操作，以及两次运行中从 `Unit ~> Bool` 到 `Unit -> Bool` 的等价、类型路径或同一证明。

### 哪些类型能与运行时箭头等价

设 C 为一般的 `(x : A) ~> B(x)`，Y 为另一个类型。在两次运行中，各给定一份从 C 到 Y 的等价。[RuntimeEquivalence](RuntimeEquivalence.agda) 的 `Compare.Given.exact` 给出以下两种数据的同构。

- 让这两份等价组成一个保持关系的等价所需的证据。
- 对 Y 左右两边的每一对共享值 y 和 z，关系 `R(y, z)` 都可缩的证明。

这里可缩指有一个中心，并且每个证据都能用路径连到中心。可缩的是**比较两个给定闭包的证据空间**，两个闭包执行时仍可产生不同结果。必要性来自两份等价在每对原像上的关系等价。反过来，在可缩的关系之间取常值到中心，就能配对原来的两份等价，保留它们的全部局部读数。同一层上，在单价性下，`For.Equal.path` 和 `strict` 对各自给定的两份类型 `Path` 或 `Id` 也给出这一判据。

只检查纯观察结果会漏掉证据本身。[Cubical.Diagrams.Comparisons](../Cubical/Diagrams.agda) 保持 `Unit ~> Bool` 左右两边的类型不变，单把每对值的关系改成 `Bool`。两边各自仍有恒等等价，任意两值都相关，所有保持关系且输出普通值的观察者仍给出恒定答案。但同一对值的 `true` 和 `false` 两份证据无法用路径连接，因而没有成对的等价、`Path` 或 `Id`。这是模型内对关系的选择，未假定能用 Spore 源码定义这样的 Y。

### 从类型推导得到隔离

[ObserverSyntax](ObserverSyntax.agda) 定义一个有类型的语法片段。`Tm Γ p A` 表示在上下文 Γ 中纯度为 p、类型为 A 的项。只有纯项能代入类型。若实参是一次计算，`call` 把实际求得的索引和对应结果装在依赖对中。纯函数可提升为运行时函数。语法中还能写高阶函数、依赖对、宇宙及其解码、`Id` 和 `Path` 的转换与运输。等价在语法内展开为函数和每个纤维可缩的证明。

[ObserverModel.For.term](ObserverModel.agda) 对推导递归，构造两份解释及其关系证明。纯观察者无需另交保持关系的证明。在给定相关环境中，取同一依赖箭头的两个任意闭包 f 和 g，即使没有生成它们的语法项，对片段内每个下述 k 都有相同答案。

```text
k : ((x : A) ~> B(x)) -> atom X
run k f ≡ run k g
```

`atom X` 的输出关系是 X 上的相等。[Observers](Observers.agda) 同时处理把闭包作为上下文变量的写法。`AtInput.Separate` 给出适用于任意同层目标 Y 的排除法。只要在一个相关环境里有一个纯测试能区分 Y 的两个值，片段中就不存在从这个运行时箭头到 Y 的等价、宇宙中的 `Path` 或 `Id`。例如，对 `Unit -> Bool` 只需传入唯一的实参，就能区分两个常值函数。因此 `Unit ~> Bool` 无法借助单价性变成 `Unit -> Bool`。`Boolean` 还排除纯 `force`。`no-demote` 只测试把返回 `false` 和 `true` 的两个常值函数提升再降级。若降级后的纯函数还分别给出原答案，就能让纯观察者分辨这两个闭包。任意 Agda 函数不受这个语法约束。

隔离定理包括以下两组高阶操作。

- [ObserverInduction](ObserverInduction.agda) 允许归纳动机同时依赖终点和相等证明，两次运行之间的关系还可依赖证明的比较。`Id.induct` 在反身处直接计算。`Path.induct` 和 `Path.transport` 的反身律、`Id` 与 `Path` 之间的往返律各有路径见证。
- [ObserverFunction](ObserverFunction.agda) 把逐点相等与函数外延用于纯函数。参数和结果可以是运行时箭头。[RelatedFunction](RelatedFunction.agda) 沿两条函数路径一起运输关系证据。[ObserverModel.For.PureFunctions](ObserverModel.agda) 证明 `Path.funext` 与 `Path.pointwise` 两向往返恢复整个解释，包含关系证明。`Id.funext` 通过路径导出，`Id.pointwise` 沿求值映射，保留反身见证。没有给 `~>` 本身加入外延性。

[ObserverComposition](ObserverComposition.agda) 允许在观察前依次绑定任意有限次 `hcom` 的结果。每一步的载体和起点都能依赖前面的结果。两次运行可以独立给出合法的侧面系统，后续侧面可以依赖前面实际填出的值。`sound` 用只代入起点的参考项比较最终观察。它只给出观察结果的等式，不能据此在源码中把 `hcom` 归约到起点。

### 用路径项给出侧面

[ObserverSystem](ObserverSystem.agda) 把每一步从 0 出发的合成写成一张有限的路径表和引用表项的面条件。表中的 `p` 必须是在当前上下文中从初值 a 到某个终值 b 的纯路径项。不同表项的终值可以不同。面条件可用端点、对角线、交和并。合成的目标可以是任意维度。每次得到结果后，下一步的类型和路径表都可以引用这个结果。

以[内核记号](../../spec/dimensions.md#对目标维度抽象)举例，设 `p` 和 `q` 都从 a 出发。下面把第二个侧面重复列出，检验相交时是否依赖分支顺序。

```text
walls = [(i = 0) ⇒ j.p@j, (i = 1) ⇒ j.q@j, (i = 1) ⇒ j.q@j]
fill  = @j => hcom A (0 → j) a walls
```

[CheckSystem.Labels](CheckSystem.agda) 在这个特例中要求每个交集上的分支都引用**同一个表项**。当维度名字的相等可判定时，`ObserverSystem.Syntax.check` 从路径表导出标签的判等，返回相容证据或使两个不同标签同时生效的具体代入。这个检查可以拒绝分别写在两个表项中、实际却定义相等的路径。它没有实现任意项的转换检查。

判定是否存在冲突时，可以把自由坐标同时代成 0。面条件只用相等、交、并和常量，已经生效的面会继续生效，分支标签也不变。于是对角线 `r = s` 可以在寻找交集时展开成“两者同为 0 或同为 1”，再交给原有的[面覆盖检查](Cover.agda)。反过来，两者取同一个端点就真的满足对角线。这个论证只用于交集是否非空。不能用两个端点覆盖自由坐标，也不能只检查路径两端就断言整条路径相等。

[PathSystem](PathSystem.agda) 用真实路径把终点的局部值运回起点的共享纤维。`Based.applied` 在任意活动面上比较每个坐标，`Change.project` 比较维度代入前后独立计算的取值。若代入后某个标签覆盖整个上下文，`Change.Full.classified` 从原填充的限制和构造出的两端接合证据恢复这条路径。单有填充的读数表并不能恢复接合证据。

[ObserverSystem.For.Step.computes](ObserverSystem.agda) 把这套计算与前面的 `hcom` 对上。`inputs` 从路径项递归产生所有侧面，`Observe.independent` 比较同一观察程序对任意两个闭包的结果，整个解释只需要程序、侧面语法和输入闭包。

### 计算实例

| 检验 | 结果 |
| --- | --- |
| [Cubical.Diagrams.CheckedSystems](../Cubical/Diagrams.agda) 用上述重复分支做两次依赖合成，再把 p 和 q 都放到 `i = 0` 检验冲突 | 合法版本在两个端点给出不同的局部见证，纯观察均为 `true`。冲突版本返回 `i = 0` 及两个分支同时生效的证明。 |
| [Cubical.Diagrams.NewFace](../Cubical/Diagrams.agda) 把两个不同的名字代成同一个名字，激活对角面 | 恢复出的布尔取反路径把 `true` 运成 `false`，恢复出的恒等路径保持 `true`。 |
| [ObserverWalls.For.Induction](ObserverWalls.agda) 在返回类型中用到相等证明本身，分别做 `Id` 和 `Path` 归纳 | 在反身处，前者返回基例。后者与基例有路径相连，但局部读数可以不同，故不能把这条路径直接加强成定义相等。 |
| [ObserverWalls](ObserverWalls.agda) 在闭包与自身相等的证明上换侧面，第二次合成的类型引用第一次的结果 | `distinct` 区分局部见证 `keep` 与 `other`。两次运输后的布尔观察都为 `true`。 |
| [ObserverExamples](ObserverExamples.agda) 把返回 b 的纯函数提升后再应用 | 纯观察得到固定答案。执行调用的第一层观察能取回 b。`Request.once` 对另一条带请求的调用证明只请求一次，返回回复 r 和 `r ~= r` 的证明。 |
| 把宇宙路径转成等价，再转回路径，沿它运输 `true` | [Cubical.Diagrams.Clients](../Cubical/Diagrams.agda) 在取反环上得到 `false`，在恒等环上得到 `true`。 |
| [ObserverTransport](ObserverTransport.agda) 在开放环境中比较语法运输和模型的 `coe` | 完整值相等，包括所有局部读数。经 `Path.to_id` 消去的路线也一致。从等价造路径时，还可与沿 `Glue` 的运输比较。 |

## 从侧面语法到内核计算

从两条具体边界开始。令 `p, q : Path[Int, 0, 1]`，`f : Int -> Int`。

```spore
@(i, j) -> Int @[
    i = 0 => f(p@j),
    j = 0 => f(q@i)
]
```

两条边界只需在 `i = j = 0` 的角上相等，此处都算出 `f(0)`。现在把第二行改成 `i = 0 => f(q@j)`。交集扩大到整条线，`j` 仍然自由。两端的结果都相等也不足以接受这次改动。反过来，若 `echo(p)` 展开并化简为 `p`，则 `f(echo(p)@j)` 可以替代 `f(p@j)`。

可用[接受](../../spec/conformance/cases/static/accept/boundary-open-coordinate.sp)、[重叠冲突](../../spec/conformance/cases/static/reject/boundary-open-overlap.sp)和[目标边界不匹配](../../spec/conformance/cases/static/reject/dimension-view-open-coordinate.sp)三个源文件复查这些行为。[ProjectionExamples.Corner](ProjectionExamples.agda) 证明两个端点检查都成功，并计算出失败的代入 `i ↦ 0, j ↦ j`。

### 检查了哪一层语法

输入从已解析的名字、纯度标记和赋型推导开始。普通纯项用 [ObserverSyntax](ObserverSyntax.agda) 的 `Tm Γ pure A` 表示。`a ≃ b` 是这个片段中的计算推导，可以组合、放进已列出的项上下文并沿普通代入重索引。`A ≈ B` 表示类型转换。改变依赖索引时，`inst` 要求实参的计算推导。

[ObserverModel.computation](ObserverModel.agda) 从 `a ≃ b` 推出 `term a ≡ term b`。它同时比较左右解释及关系证据。覆盖透明定义的展开、纯函数 β 和 η、纯 `let`、依赖对投影和重建、已知布尔分支、`Id.induct` 和 `Id.transport` 在反身处的计算、`Id.to_path` 和 `Id.pointwise` 在反身处的计算，以及纯函数上 `Path.funext` 和 `Path.pointwise` 的双向复合。[ObserverWalls.For.Induction.no-conversion](ObserverWalls.agda) 在路径归纳的反身处给出反例。结果与基例有路径相连，局部读数却不同。这里没有把相等证明自动反射成计算规则。

[SideSyntax](SideSyntax.agda) 用纯项表示顶点、路径和多种类型间的二元操作。表达式可以嵌套操作、投射路径或反身路径、应用维度抽象。每次引用携带到选定代表的计算推导。`normal` 把已知端点和代入化简，只留下[顶点、自由投影和操作树](SideTerms.agda)。只需名字可判等。不同名字即使有相同的解释，也可能被拒绝。这里没有从任意两个 `Tm` 搜索转换推导。

[SideInterpretation](SideInterpretation.agda) 给出两种独立的求值。`direct` 在一次维度赋值下解释原表达式，`section` 同时保留共享值和全部局部读数。`preserves` 和 `correct` 分别证明先化简再解释会得到相同的结果。`slice-section` 连接两种求值。把自由名字代成终点时，共享值可能改变。[SideModel.natural](SideModel.agda) 用原路径比较新旧值，连同和各次读数接合的证据一起运输。

### 从局部条件构造填充

[FaceCases](FaceCases.agda) 为端点、维度等式、交和并生成有限组代入。每组都是实际解，任意解都由其中一组继续代入得到。在 `i = j` 下可以只合并名字，无需确定端点。因此 `i = j` 不能推出 `j = 0 | j = 1`。这里的对角线属于[内核面条件](../../spec/glue.md#s-glue)，源码 `@[...]` 的条件仍限于本组名字和端点。

[CheckSides](CheckSides.agda) 在每个面下比较侧面在 r 处的值和起点，在每个交集上保留新鲜填充坐标 z，比较整条线。[SideExamples.Local](SideExamples.agda) 的例子用下列内核记号表示。

```text
cap   = f(p@i, a)
walls = [(j = 0) ⇒ z.f(p@z, p@j), (i = j) ⇒ z.f(p@z, a)]
fill  = @z => hcom A (i → z) cap walls
```

设 `p@0 ≡ a`。第一条侧面依靠 `j = 0` 才能接上起点，删除条件会被拒绝。合并 i、j 后第二条处处成立。[SideFill](SideFill.agda) 构造合成所需的侧面和接合证据。`Recompute.Again.project` 证明沿任意维度代入重新检查并构造的填充与之前的填充一致。[SideSection](SideSection.agda) 和 `SideInterpretation.Restricted.whole` 进一步证明，在代入后生效的面上，完整结果等于对相应源码侧面直接求值的结果。

### 只在指定面下有类型的返回值

设 `p : a ~~ b`，`f : (x : A) -> B(x)`，`y : B(a)` 且 `q : f(a) ~~ y`。考虑

```text
hcom B(p@i) (0 → t) f(p@i) [i = 0 ⇒ z.q@z]
```

`i = 0` 时才有 `B(p@i) ≡ B(a)`。无需把 q 延拓到每个 `B(x)`。在这一面上，目标 t 处应当得到 `q@t`，在 1 处得到 y。把条件换成全体或把起点改成 1 都未必合法。[BoundaryExamples.Example.LeftWall](BoundaryExamples.agda) 给出接受、拒绝和计算推导。[实际源码](../../spec/conformance/cases/static/accept/boundary-restricted-fibre.sp)也可只在起点使用 `x : B(a)`，[扩大到两个端点](../../spec/conformance/cases/static/reject/boundary-wrong-fibre.sp)会失败。

[FibreRules](FibreRules.agda) 允许每个分支在指定顶点的纤维中单独给出声明。相交的分支必须选用同一组局部声明，并通过整条线的比较。初值由纯函数 f 应用到索引项得到。[FibreFill](FibreFill.agda) 和 [FibreSection](FibreSection.agda) 沿指定的索引等式比较值。[SourceFibre](SourceFibre.agda) 给出最终的源码结论。

| 定理 | 在模型中得到的等式 |
| --- | --- |
| `Fill.at-cap` | 填充在 r 处等于 f 应用到原始索引项的结果。 |
| `Restricted.along` | 先解释原始项，再按编译、代入和局部索引匹配产生的那条路径运输结果，得到原侧面的值。 |
| `Restricted.whole` | 把索引和结果打包成依赖对，两边的完整值相等。 |

第二条比只比较依赖对更强。[Cubical.Diagrams.SourcePaths](../Cubical/Diagrams.agda) 从使用透明定义和两种 β 归约的侧面恢复布尔取反自环。沿这条路径运输 `true` 得到 `false`，所以 `(Bool, true)` 和 `(Bool, false)` 作为依赖对相等。若换成恒等路径，运输后仍为 `true`。

[ObserverSides.Observe.independent](ObserverSides.agda) 把两类合成的结果依次绑定到同一个纯观察程序。后续步骤可依赖之前实际得到的值。在相关环境中，把依赖运行时箭头的输入换成任意另一个闭包，最终 `atom Y` 观察相等。证明中用共享值构造参考程序。它不允许把 `hcom` 直接重写成初值。

[LocalObserver](LocalObserver.agda) 给出一次这样的观察。取闭包 `c : Unit ~> Bool`，用 `c ~= c` 的两个证明做上例中 p 的端点。返回族为 `B(x) = (x ~= x)`。后续程序先沿返回的证明运输布尔值，再沿 x 运输。索引在两端分别带有 `other` 和 `keep` 标记，纯观察对返回任一布尔值的闭包都算出 `true`。`independent` 还证明换成任意两个该类型的闭包，观察结果仍然相等。这里对运行时闭包使用路径的能力只存在于模型中。

### 维度类型和投影的源码归约

下表对照[维度规则](../../spec/dimensions.md)和 [Spore 提交 `af20300`](https://github.com/spore-lang/spore/commit/af20300adce87cd9382884675708fd81ed5d6f10)。左栏是实现中处理该判断的位置，右栏是 Agda 中重建的规则与证明。

| 内核步骤 | 已验证的性质 |
| --- | --- |
| [分解面条件](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/dimensions.rs#L6-L97) | [Clauses](Clauses.agda) 对并做插入，对交做带冲突检查的组合，删去已覆盖的子句。`live`、`include`、`recover` 证明保留下来的每个子句可满足，分解前后在所有代入下都覆盖同一批点。列表中重复的相同赋值表示同一个映射。 |
| [按受限的返回类型检查每条边界](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/dimensions.rs#L159-L222) | [SourceBoundary.Block](SourceBoundary.agda) 区分本组和外围名字。右侧能同时使用两组。可以从一个右侧表达式自动生成所有分支，也可在各子句下分别提供已赋型的纯项。`BoundaryRules.Well` 比较受限的类型和交集处的结果。 |
| [检查维度抽象](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/dimensions.rs#L223-L288) | [BoundaryRules.Introduces](BoundaryRules.agda) 把函数体作为全体上的分支加入检查。`SourceBoundary.Model` 同时解释普通依赖调用和只在某个顶点有类型的调用。`on-face` 分别处理化简实参和对齐预期类型这两步产生的运输。 |
| [完整投影](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/normalize.rs#L379-L395) | [Projection](Projection.agda) 先查原始边界，再展开透明头并做 β，仍未决定时保留中性投影。`Move.stable` 允许后续代入使更早的分支生效。`SourceBoundary.AtType.Given.Apply.reduction` 比较归约结果与规范化后整个维度函数的应用。 |
| [部分应用](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/dimensions.rs#L300-L354) | [SourceBoundary.Prefix](SourceBoundary.agda) 用新鲜前缀证明，先分解成子句再投影，与投影原条件得到同一形状。`Save.original` 保留完整应用的原始边界计算，哪怕在剩余类型中已经看不到这个面。 |
| [检查更强目标](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/dimensions.rs#L386-L435)、[比较边界形状](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/dimensions.rs#L437-L465) | `Projection.Against.verify` 在每条目标子句的通用代入下计算源投影。成功时推出任意代入的结果，失败时给出具体反例。[BoundaryView.Candidate](BoundaryView.agda) 证明该比较与此表达式片段内的目标要求互相推出。类型相等还要求双向覆盖。 |
| [类型导向的比较](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/views.rs#L171-L222)和[省略已存视图的投影比较](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/normalize.rs#L854) | `UnitAt` 允许 `Unit` 的值满足额外边界。`Retype.After.sound-at` 在同一个环境按已检查的边界转换后，证明先前相等的投影在进一步代入后仍有相同的解释，比较时包含返回值转换。[ViewsAt.Get](ProjectionExamples.agda) 中两边在代入端点后甚至有不同的弱头形式。 |
| [检查实际经过的纤维](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/kan.rs#L425-L453) | [Reachable](Reachable.agda) 沿实际坐标拉回条件，并对已暴露的表达式检查后续应用。`Diagonal` 验证 `p@(i,i)` 不经过 `x = 1 & y = 0`，却会在 `i = 1` 经过 `x = 1 & y = 1`。后续检查须在已暴露的项上对代入稳定。 |
| [严格取得带效果的维度函数](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/dimensions.rs#L343-L354) | [StrictProjection](StrictProjection.agda) 在受保护计算模型内证明，后续不使用结果、多次使用结果、直接命中边界时都保留取得函数的计算。一次请求仍然只有一次，永远静默的计算仍然静默。 |

**从一份右侧表达式生成各个子句。** [SourceClauses](SourceClauses.agda) 从一组带条件的表达式出发。对每个保留下来的子句，把它指定的维度代成端点，其余维度和外围变量保持自由。例如[这段源码](../../spec/conformance/cases/static/accept/boundary-restricted-fibre.sp)只写了一次 `f(p@i)`。

```spore
@i -> B(p@i) @[i = 0 | i = 1 => f(p@i)]
```

[BoundaryExamples.Example.Map.generated](BoundaryExamples.agda) 算出与手写 `i = 0 => f(a)` 和 `i = 1 => f(b)` 完全相同的两条剩余表达式。`expand` 和 `recover` 分别证明原分支在拆分后仍有对应项，以及每个生效的子句都能还原为原表达式。条件不可能成立时，没有输出行，原表达式仍须是作用域内的纯项。

[SourceClauses.For.Check.decide](SourceClauses.agda) 只检查拆分后的行，返回原声明的相容性证明或冲突见证。[BoundaryRules.Source.AtType.Along](BoundaryRules.agda) 在同一份代入下把每条生效的子句映回原分支。原声明相容时，各子句也相容。若检查发现冲突，`report` 给出对应的两个原分支和原封不动的失败代入。

如果单行的类型就有问题，两个分支可以指向同一行。例如把上例的右侧换成[只在起点纤维中给出的 `x : B(a)`](../../spec/conformance/cases/static/reject/boundary-wrong-fibre.sp)，[AtStart.at-end](BoundaryExamples.agda) 直接算出失败发生在 `i = 1`，此时要求的是 `B(b)`。

[RefineExtension](RefineExtension.agda) 只要求两组边界在任意代入下都能相互匹配，匹配的剩余表达式相等。因此也能处理重排和重复。`preserve` 与 `reflect` 证明两边同时通过或同时不通过边界检查，`introduce` 与 `invert` 对维度抽象给出相同结论。`TermsAt.reduces` 证明每次投影的弱头形式一致，包含两边都没有命中边界的情况。`SourceClauses.For.Check.Given.Apply.computes` 把拆分后的投影直接与原右侧表达式在原条件下的解释比较。

**为什么要规范化接合证据。** [Extension.Ext](Extension.agda) 包含应用结果及其在每个面上的接合证明。若两次声明相同的全体边界，两个接合证明可以分别是恒等路径和取反自环。[ProjectionExamples.Duplicate](ProjectionExamples.agda) 给出投影结果完全相同、原始记录却不相等的例子。这说明一种直接解释会丢失信息，不能据此推断 Rust 检查器接受了错误程序。

[CanonicalExtension](CanonicalExtension.agda) 先在新鲜坐标上归约。得到表达式时从剩余语法的相容等式重建接合，保留中性头时仍从环境取值。只对可判等的语法使用等式证据唯一性。`converts` 把新鲜比较提升到整个规范表示，`Substitute.sound` 证明把普通变量换成另一个维度函数后仍然保义。这个构造没有要求高阶载体的路径唯一。

`RefineExtension.Interpret.Apply.whole` 进一步比较拆分前后的完整记录。它沿新分支选中的旧分支延续接合，再用 [BoundaryModel.same-trans](BoundaryModel.agda) 证明这条复合路径等于直接从新语法重建的接合。这里比较的是按给定分支对应关系转换后的规范表示，没有声称任意两套原始接合都能互相还原。

`--two-level` 把语法推导放在外层严格宇宙。上述比较从已解析、已赋型的片段生成规范表示。下面进一步从一份尚未赋型的右侧表达式生成各个分支。

### 按面推断空列表的元素类型

[这个例子](../../spec/conformance/cases/static/accept/boundary-implicit-result.sp)的难点是 `p@i` 只有在端点才显露出列表类型。同一个 `empty()` 需要两个不同的隐式实参。

```spore
fn empty[A: Type]() -> List[A] { [] }
fn line(p: Path[Type@<0>, List[Int], List[Bool]]) {
    @i -> p@i @[i = 0 | i = 1 => empty()]
}
```

| 子句 | 受限的期望类型 | 生成的调用 | 归约结果 |
| --- | --- | --- | --- |
| `i = 0` | `List[Int]` | `empty[Int]()` | `[] : List[Int]` |
| `i = 1` | `List[Bool]` | `empty[Bool]()` | `[] : List[Bool]` |

[ImplicitLists](ImplicitLists.agda) 的输入是解析后的 `[]`、省略实参的调用或带显式实参的调用。环境标明哪个名字指向这条纯定义，哪些名字未绑定或有副作用。元素类型使用可判等的语法标签。路径的两个端点可以是不同的列表类型，也可以不是列表。固定实参为 [`Int`](../../spec/conformance/cases/static/reject/boundary-explicit-result.sp) 会在终点失败。若把条件改成 [`i = 0 | j = 1`](../../spec/conformance/cases/static/reject/boundary-implicit-neutral.sp)，第二条子句的 `i` 仍自由，无法推断实参。

1. [ListClauses.Check](ListClauses.agda) 对每个保留的子句只代入已知坐标，向同一个右侧提供[受限的期望类型](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/dimensions.rs#L178-L201)。调用据此[收集结果约束](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/calls.rs#L106-L113)。`sound` 和 `complete` 证明，逐子句成功等价于在原条件成立的所有代入下都有赋型推导。`Output.combine` 还允许 `empty()`、`[]` 与 `empty[Bool]()` 在同一边界上相交。
2. [ListBoundary 中的 `Build`](ListBoundary.agda) 的 `generate` 生成既有的 `Expand.CheckedRhs`。`Spine` 只给出列表的形状，由 Agda 从具体子句自动恢复。`exact` 证明经原接口编译得到的行逐一等于检查器输出。[ListExamples](ListExamples.agda) 以绑定的 `p` 为参数，`left` 和 `right` 分别具有表中的内核类型。
3. [ListCall.reduces](ListCall.agda) 把隐式参数解释为类型代码。展开定义、做 β 归约、把代入推入空列表，再转换元素类型，就得到 `call A ≃ nil`。[Model.computation](../Model.agda) 证明这些步骤保义。`At.source` 沿实际索引等式运输透明调用的结果，`Apply.kernel` 证明命中原面时投影的结果和纯内核的解释相同。给定满足边界的 `f`，`Project.Given.start-value` 和 `finish-value` 分别把 `f@0` 和 `f@1` 对应到 `left` 和 `right`。

**后续代入可以改变子句，仍然生效的推导保持一致。** `Given.stable` 允许任意选择两次的面证据。`Change.From` 允许把维度改名、设成端点或合并，还可同时代入外围变量。`agrees` 在对齐两次的期望类型后比较完整推导，`rechecked` 比较独立检查得到的整列推导和从原推导重建的结果。例如把 `(i = 1 & j = 0) | (i = 0 & j = 0)` 限制到 `j = i`，第一条子句消失，第二条留下 `empty[Int]()`。这只要求语法标签可判等，没有对解释后的元素或其路径作相同要求。

**空面需要区分两种操作。** 令条件为 `i = 0 & j = 0`，代入 `j = 1` 后已检查的边界没有剩余行。若保留原始 `empty()` 并用恒假的条件重新检查，[实现仍会在外围上下文合成纯项](https://github.com/spore-lang/spore/blob/af20300adce87cd9382884675708fd81ed5d6f10/crates/sporec-typeck/src/dimensions.rs#L179-L183)。此时 `p@i` 仍自由，调用缺少类型提示。`sufficient` 和 `necessary` 刻画了重查成功的充要条件，`no-rerun` 给出上述反例。显式调用在空面上仍要检查名字和纯度。这里讨论的是重写条件后从头检查源码。[部分应用](../../spec/dimensions.md#s-dimension-apply全应用和稳定的部分应用)按原形式维度投影已有的边界。

### 从隐式调用到依赖应用

[依赖调用用例](../../spec/conformance/cases/static/accept/dependent-implicit-call.sp)中的 `build` 有两个独立的推断来源。设 `x : Int`、`q : Id[Int, x, x]`，且 `p` 是从 `List[Int]` 到 `List[Bool]` 的类型路径。

```spore
fn build[A: Type@<0>, B: Type@<0>](x: A, e: Id[A, x, x]) -> List[B] { [] }
fn recall[A: Type@<0>, x: A](e: Id[A, x, x]) -> A { x }
fn forward[A: Type@<0>](x: A, e: Id[A, x, x]) -> Id[A, x, x] { e }
fn pick[A: Type@<0>, x: A]() -> A { x }
fn choose[A: Type@<0>, x: A, e: Id[A, x, x]]() -> Id[A, x, x] { e }
```

| 源码 | 推断的隐式实参 | 如何检查 | 归约结果 |
| --- | --- | --- | --- |
| `build(x, q)` 在 `i = 0` | `[Int, Int]` | `x` 决定 `A`，`p@0` 决定 `B` | `[] : List[Int]` |
| 同一次调用在 `i = 1` | `[Int, Bool]` | 仍须按 `Id[Int, x, x]` 检查 `q` | `[] : List[Bool]` |
| `recall(q)` | `[Int, x]` | 从 `q` 的类型中同时恢复类型和值，两个端点必须相符 | `x : Int` |
| `forward(x, q)` | `[Int]` | 把实参 `x` 同时代入第二个参数和结果类型 | `q : Id[Int, x, x]` |
| `pick[_, x]()` | `[Int, x]` | 仅由显式给出的 `x` 的类型确定 `A` | `x : Int` |
| `choose[_, _, w]()` | `[Int, y, w]` | `w : Id[Int, y, y]` 一次确定前两个占位符 | `w : Id[Int, y, y]` |
| `unpack(r, q)` | `[Int, Bool, x, y]` | 先从 `r` 恢复 `B, y`，再从 `q` 恢复 `A, x` | `x : Int` |
| `across(x, y, q, r)` | `[Int, Bool]` | `q` 依赖较早的 `x`，`r` 依赖 `y` | `q : Id[Int, x, x]` |

Rust 检查器会为 `pick` 的 `x` 和 `choose` 的 `e` 给出 `W_IMPLICIT_UNINFERABLE`。这两个参数无法从普通实参或结果类型推断，需要由调用者补传。对 `choose`，补传的证明还约束了前两个参数。若先把第二个参数固定为另一个 `x : Int`，关于 `y` 的证明[不能通过该次检查](../../spec/conformance/cases/static/reject/dependent-implicit-supplied.sp)。

[有序端点用例](../../spec/conformance/cases/static/accept/dependent-implicit-endpoints.sp)进一步区分了等式的两个端点。下面的 `q : Id[Int, x, y]` 可以同时确定 `A`、`x` 和 `y`。

```spore
fn finish[A: Type@<0>, x: A, y: A](e: Id[A, x, y]) -> A { y }
fn carry[A: Type@<0>, x: A, y: A, e: Id[A, x, y]]() -> Id[A, x, y] { e }
fn relay[A: Type@<0>, x: A, y: A, z: A](q: Id[A, x, y], r: Id[A, y, z]) -> Id[A, x, y] { q }
```

- `finish(q)` 归约到 `y`。即使上下文里有 `q`，[用 `refl(x)` 证明 `finish(q) ~= x`](../../spec/conformance/cases/static/reject/dependent-implicit-reflection.sp) 仍然失败。一个等式证明不会让两个变量在转换中变成同一个变量。
- `carry[_, _, _, q]()` 恢复出 `[Int, x, y, q]`，返回 `q`。[交换两个端点](../../spec/conformance/cases/static/reject/dependent-implicit-orientation.sp)会使补传的证明失去所需类型。
- `relay(q, r)` 从两个证明中推断同一个中间参数。若 `r : Id[Int, y, z]`，返回 `q`。若 `r : Id[Int, x, z]`，[两次推断冲突](../../spec/conformance/cases/static/reject/dependent-implicit-middle.sp)。

**求解与赋型。** [Matching](../Inference/Matching.agda) 处理任意有限个位置。模式由刚性代码、隐式参数、先前的普通参数和可分解的名义构造组成。`Grounded` 只看每个待解位置是否在约束中出现。`Problem.recover` 证明任意长度正确、满足全部等式且有上述来源的解都由搜索恢复。`solve` 判定是否存在这样的解，`principal` 给出唯一性。解的唯一性针对规范形代码。

[Call](../Inference/Call.agda) 从调用环境、声明、补传实参、普通实参和可选的期望类型产生这些约束。[Telescope.assemble](../Inference/Telescope.agda) 依声明顺序重建整组有类型的实参。每个参数的类型只代入它前面的实参，结尾记录实际输入向量。比如另一个 `y : Int` 并不使 [`Id[Int, y, y]` 可以代替 `Id[Int, x, x]`](../../spec/conformance/cases/static/reject/dependent-implicit-index.sp)。缺少 `B` 的来源时不能默认求解，显式指定的 `B` 也[不能随侧面改写](../../spec/conformance/cases/static/reject/dependent-implicit-result.sp)。

**从声明到内核。** [CallDefinitions](CallDefinitions.agda) 中的 `Shape.Builds` 从左到右检查任意有限个绑定。可以引入小类型 `A : Type@<0>`、某个先前类型的值 `x : A`，以及两个先前的值之间的证明 `q : Id[A, x, y]`。这些绑定不必相邻。两个端点可以重合，可以一个隐式、一个显式，也可以按声明顺序的逆序出现。`Find` 和 `Search` 分别定位它们，检查所引用的是同一个类型绑定。函数体可以构造 `[] : List[A]`，也可以返回任意一个已绑定的值或证明，返回类型必须相符。上表最后两行取 `x : Int`、`y : Bool`、`q : Id[Int, x, x]` 和 `r : Id[Bool, y, y]`。在 [`unpack`](../../spec/conformance/cases/static/accept/dependent-implicit-call.sp) 的声明里，`x` 和 `y` 也是隐式参数。

`Compile.compile` 沿着同一份结构推导建立开放内核上下文、函数体和 [`Implements`](../Kernel/Elaboration.agda) 所需的解释。每个前缀都记录源码的类型和取值位置，以及它们与内核变量的对应。每加入一个绑定，[Telescope.Extension](../Inference/Telescope.agda) 保证已读出的旧位置保持不变。`Compile.readback` 证明对该声明的任一成功调用，源码展开和内核归约选中同一个列表构造或同一个局部变量，且分类相符。证明只用声明和调用推导，无需为每个函数编写实例。

**转换保义。** [Spine.beta](../Kernel/Spine.agda) 对任意有类型的开放函数体和有限串依赖应用，证明逐项应用和同时代入之间的内核转换。[Elaboration](../Kernel/Elaboration.agda) 的 `Return.Select` 记录函数体如何取出一个变量或构造空列表。`Given` 和 `Compiled` 从实参推导产生应用、归约和 `refl` 证明。[Model](../Model.agda) 解释跨越绑定、复合转换和反向转换的计算规则。[开放上下文实例](CallExamples.agda)保留输入的证明变量，不要求任意两个 `Id` 证明相等。`recall(q) ~= y` 在 [`refl(y)` 处失败](../../spec/conformance/cases/static/reject/dependent-implicit-conversion.sp)。

**开放上下文。** [CallReplay.Context](CallReplay.agda) 按源码顺序验证调用者的每个声明。每个类型只能使用此前的绑定，失败查询也要单独通过这项检查。[CallLocals](CallLocals.agda) 先为每个已声明的值保留一个位置，再按载体、左右端点和证明变量取出相应的等式见证。只有合法的查找能构成位置。无需为未声明的值或任意两个端点提供填充值或证明。

Agda 的[内核模型](../Syntax.agda)用 `block` 在同一前缀上同时引入一组互不依赖的变量。`Positions` 要求每个位置都有界，且不同的键对应不同的位置。[模型解释](../Model.agda)将它们解释为按键取值的依赖函数。`supply` 同时代入，`sub-slot` 给出取回指定实参的计算规则。该分组只用于表示证明上下文，没有增加 Spore 的源码构造或判等规则。

`Caller.Reading` 给出任意赋值下的读回定理。反过来，`Caller.FromEnv` 从任意内核环境取出值和证明，`roundtrip` 证明依这些赋值重建的是原环境。`Instantiate.Evaluate.commutes` 证明先代入开放内核项再求值，与先求出实参的值再建立赋值一致。证明变量的代入沿同一组值变量的转换进行。`CallExamples.Endpoints.AssignmentAt` 对任意载体上的 `a, b` 和任意 `p, r : a ≡ b` 验证 `finish` 读回 `b`，`carry` 读回实际传入的 `r`。

例如，`x` 和 `y` 都是 `Int`，`v` 和 `w` 都是 `Id[Int, y, y]`。对照 `other` 和 `last_proof`，`recall(w)` 归约到第二个值 `y`，`forward(y, w)` 归约到第二个证明 `w`。仅凭类型相同[不能用 `refl(v)` 证明返回值等于 `v`](../../spec/conformance/cases/static/reject/dependent-implicit-witness.sp)。

**后续代入。** [FibreCheck](FibreCheck.agda) 同时服务于原来的列表规则和[一般调用](CallClauses.agda)。`Change.From.rechecked` 比较重新拆分后的整列推导，`Given.inferred` 比较全部隐式实参。[CallKernel.Wall.stable](CallKernel.agda) 将任意进一步的维度代入和普通内核代入放在一起，证明原调用的解释沿实际索引等式运输后，等于新推导归约所得的解释。`Recheck.Accepted.commutes` 允许重写条件后重新检查。`square` 的两个形式维度合并后只留下 `build[Bool, Bool](x, q)`，不必把新子句和旧子句按位置配对。结果类型可以有非平凡的路径。维度作用于条件和期望类型，声明和普通实参的代码在这里保持固定。

**单次调用的接口。** [CallReplay](CallReplay.agda) 从源码判定中取回每一行观察的推导。[Elaborated.Exact.Row](CallContext.agda) 的 `matches` 核对整行，`readback` 固定该行的结果类型和构造参数或变量位置。`computes` 和 `after` 分别给出开放赋值下和任意后续内核代入下的等式。[开放例子](CallExamples.agda)检验了同型的两个证明能否分别取回。

### 嵌套调用和转换判定

给定 `q : Id[Int, x, y]`，考虑[下面的调用](../../spec/conformance/cases/static/accept/dependent-implicit-tree.sp)。

```spore
finish(hold(keep(x), keep(y), q))
```

1. `hold` 的第三个参数需要 `Id[Int, keep(x), keep(y)]`。两个端点分别可转换到 `x` 和 `y`，因此可以传入 `q`。
2. `hold` 的返回类型仍含有 `keep(x)` 和 `keep(y)`。`finish` 从中恢复隐式实参 `[Int, keep(x), keep(y)]`。它返回第二个端点，整个表达式归约到 `y`。
3. 直接补入 `[Int, x, y]` 会得到相同的结果。保留未归约的实参树才能检出这种来源变化。同样，`first(xs, empty())` 即使只返回 `xs`，[也得检查第二个实参](../../spec/conformance/cases/static/reject/dependent-implicit-unused-child.sp)。

**从源码到整棵树。** [ExpressionScope](ExpressionScope.agda) 按声明顺序推断调用者参数的类型。重建时只开放已经检查的前缀，再逐个核对分类。参数类型中即使有调用，或参数从未出现在函数体里，也要经过这一步。`Type@<0>` 在上一级分类。

[Expression](Expression.agda) 的 `WithPrefix.derive` 递归处理局部名、`List`、`Id`、`~=`、列表字面量、`refl` 和带占位符的调用。每个调用节点都复用前文的 `Call`、`Matching` 和 `Telescope`。[Decoration](../Inference/Decoration.agda) 把解对应到原来提供约束的表达式。[Rule](../Inference/Rule.agda) 让子推导的结果成为下一次检查的输入，并证明同一判定的有效证据给出一致的结果。

期望类型传到哪里会改变判定。`first([], keep(xs))` 可借后一个参数推断列表元素类型。`keep([[], [keep(x)]])` 也可以从后一个元素开始。预探失败时可以继续寻找线索，正式检查仍须覆盖全部元素。普通嵌套调用能用显式指定的参数类型，如 `keep[List[Int]](empty())`。未给出这一提示时，不能自动把列表字面量的规则用在任意调用上。见[字面量](../../spec/conformance/cases/static/accept/dependent-implicit-literal-hints.sp)和[嵌套列表](../../spec/conformance/cases/static/accept/dependent-implicit-list-elements.sp)。

**从整棵树到内核。** [ExpressionTrace](ExpressionTrace.agda) 记录每处调用的完整赋型和归约证据。[ExpressionCore](ExpressionCore.agda) 用同一棵树重建各个实参和有类型的应用，包括后来被投影丢弃的子树。严格的 `Layout` 只提供形状，具体值和证明来自[内核环境](ExpressionKernel.agda)。[开放模型](ExpressionModel.agda) 允许任意基本类型解释 `X : Code → Set` 及满足上下文的赋值。等式证明以原值传递，`p q : Id[Int, x, y]` 不能只凭类型相同就[互换](../../spec/conformance/cases/static/reject/dependent-implicit-distinct-proofs.sp)。

[ExpressionDefinition](ExpressionDefinition.agda) 在形参上下文中用同一判定检查可达定义。只在开放结果归约为某个形参或空列表、且满足 `Shape.Builds` 时，才导出供调用使用的指令。例如 [`twice(x) = keep(keep(x))` 和 `keep(x) = x`](../../spec/conformance/cases/static/accept/dependent-implicit-definition-trees.sp) 导出相同的投影。`Link.Declared` 还按模块中的原声明位置绑定实际函数体。`Expansion.computes` 把调用和将未归约实参同时代入该函数体的结果联系起来，`specializes` 对其类型给出同样的转换。

[ExpressionSubstitution](ExpressionSubstitution.agda) 从调用推导恢复每个形参位置的实参和依赖类型，沿赋型的代入拉回解释环境。在 `Unfold.AtType` 中，`same` 比较原应用与放入调用者环境的开放函数体，`commutes` 证明两边先作任意后续内核代入再求值仍相同。代入按位置取实参，同一规范形的两处出现可以有不同的展开。

**可转换性与比较深度。** [Conversion](../Inference/Conversion.agda) 用刚性构造的合同、投影和空列表的展开定义转换关系。规范化只读指令和表达式，忽略回放附带的归约结果。对有规范形的项，`Compare.decide` 证明可转换当且仅当规范形相同。成功赋型的树为各位置提供规范化证据。[ExpressionReplay](ExpressionReplay.agda) 的 `Conversion.decide` 同时判定两项的类型和项本身。`Pair` 能在合法程序中返回否定答案，`Compare` 则检查 `x ~= y` 的两个端点和 `refl(z)` 里的第三个表达式。[ExpressionFaces](ExpressionFaces.agda) 在一个源码条件拆出的各个子句上使用同一判定，并将 `FibreCheck` 的后续限制和重新检查定理用于整棵树。

`Substitute.stable` 允许以仍可归约的表达式作代入，要求固定空列表使用的标记。`Total.commutes` 证明规范化与这种代入相容。不同的开放项在代入后可能相同，保留否定结论需要额外的区分条件。[ExpressionExamples.Identify](ExpressionExamples.agda) 将两个证明位置合并，展示这个限制。

[Comparison](../Inference/Comparison.agda) 保留了按深度扣减的旧判定，供回归对照。零层仍能识别相同语法，正深度可以展开透明的头，向刚性子项递归才扣除深度。`ExpressionCore.Comparison` 按检查器的名义类型、列表记录和 `refl` 实例分组。`sound` 证明任意深度接受都可靠，`eventually` 给出从树算出的充分深度，`classify` 把否定答案分为不可转换和深度不足且可以重试。这个深度上界不要求最小。

### 定义展开与结构递降

[Unfolding](../Inference/Unfolding.agda) 把一次调用的名字和实参放进同一个请求。定义体可以返回原子、构造新项，也可以在多个位置发起下一次调用。`Calls` 遍历整个定义体，终止证据必须覆盖其中的每一次调用。`Converts` 由定义展开、合同、自反、对称和传递生成。

- `reachable` 从求值推导得到所有可达调用的终止证据，`local` 给出反向构造。求值结果唯一。
- `transports` 沿转换双向搬运求值推导。只要两个待比较的项各自可求值，`Compared` 就能决定它们是否可转换。若整个调用关系良基，可以直接用 `Total.Compare`。`agrees` 保证不同终止证据和比较策略得到同一个值。
- `Substitute.Compatible.stable` 允许把原子替换为仍含调用的项。对应的定义体只需逐条可转换，保持转换不要求代入项能求值。
- 固定原项的求值结果和各位置预期的像。`Evaluation.preserve` 与 `required` 证明，代入后得到预期结果的充要条件是原结果中出现的每个位置都能求到指定的像。例子中第 0 位经过辅助函数得到 7，第 1 位会无限递归。只用第 0 位时得到 7 并排除 8，加入第 1 位后则无法得到预期的数对。
- `Compose.sequential` 将连续两次代入合成为一次，`compatible` 证明合成后定义体仍逐条可转换。第二次代入也作用于第一次放进去的项。同一张表将 0 换成 1、1 换成 2，作用于 0 一次和两次的结果不可转换。

[Resolved](../Inference/Resolved.agda) 将原有的名义应用、形参投影和空列表编译为上述请求。请求的索引保留完整的已赋型树，投影还带实际实参位置的查找证据。`forward`、`backward` 证明原有转换与新关系双向相容。判断时无需信任检查器报告的归约结果。

[Structural](../Inference/Structural.agda) 只在继续比较子项时计入展开开销。两侧单独计数，同级子项共用父项给出的初始额度。每次比较可以给出转换、反证，或说明额度不足。只有前两种结果能回答是否可转换。`ExpressionAudit.Audit.within` 所用的充分上界由整张表计算得到，不要求最小。

[Progress](../Inference/Progress.agda) 证明结构比较中的递归边良基。对每一侧，直接访问原有子项会减小高度。展开后若只剩一格，且新头的高度不超过原项，仍可沿更矮的子项继续。其他展开、重命名或 η 比较产生的新项消耗额度。已耗尽一侧的高度不参与度量，因此即使这一侧增长，另一侧仍必须严格下降。

[HeadComparison](../Inference/HeadComparison.agda) 直接比较两个未归约的项。它只展开当前需要的头，遇到构造不一致就可以返回。即使另一个字段含有无法求值的循环，`Unfolding.cancel` 仍能将整个构造的转换分解为各字段的转换，因而单个字段的反证足以排除整个转换。

- `compare k n m s t` 允许每次求弱头时展开至多 `k` 条定义方程。两侧继续比较子项的起始额度分别是 `n` 和 `m`。停在求头和停在子项有不同的原因，均不能推出不可转换。
- `Bound.sufficient` 从两边的求值推导构造充分上界。每条定义展开和每层刚性构造计一层，取最长路径再加一。三个额度都达到此界时，直接判定一定给出答案。
- `Safe` 可以分别证明各侧的实际递归步骤始终有足够额度，`covered` 再将其合成一次完整判定。列表的证明用这种方式得到与长度无关的界。

### 对照 Rust 检查器

在编译器仓库执行 `SPORE_SPEC=/path/to/spore-spec mise run replay:calls`。加上 `--keep` 可在任务打印的目录中保留验证通过的 `ObservedCalls.agda` 和证明依赖。规范仓库的 `mise run test:proofs` 可单独检查模型和[递归组合示例](ExpressionExamples.agda)。回放从解析树读取源码，另从实际检查器读出未归约的项、隐式实参、逐项特化的类型、约束子句和归约结果。Agda 独立重算，成功时用 `certificate` 核对整棵树，失败时用 `impossible` 排除该判定的推导。Rust 还要求错误落在指定表达式内。

| 检查器步骤 | 对应的证明或核对项 |
| --- | --- |
| [构建检查环境](https://github.com/spore-lang/spore/blob/770ad8a39d4bfdc0a42dc09cff76a6f589e764fc/crates/sporec-typeck/src/lib.rs#L363-L385) | 在测试构建中保留 `elaborate` 的 `Checker`，使用原模块和局部键。`Header` 独立检查参数顺序和每个参数的类型。 |
| [补传与占位符](https://github.com/spore-lang/spore/blob/770ad8a39d4bfdc0a42dc09cff76a6f589e764fc/crates/sporec-typeck/src/solve.rs#L150-L207)、[收集名义约束](https://github.com/spore-lang/spore/blob/770ad8a39d4bfdc0a42dc09cff76a6f589e764fc/crates/sporec-typeck/src/solve.rs#L260-L304) | `Call.In`、`Matching.Problem`、`Decoration` |
| [实参与期望结果](https://github.com/spore-lang/spore/blob/770ad8a39d4bfdc0a42dc09cff76a6f589e764fc/crates/sporec-typeck/src/calls.rs#L94-L211)、[列表字面量](https://github.com/spore-lang/spore/blob/770ad8a39d4bfdc0a42dc09cff76a6f589e764fc/crates/sporec-typeck/src/infer.rs#L741-L796) | `prepare`、`sequence`、`Invoke`、`Over.assemble` 和实际的 `Call`、`Instantiate`、`List.Item` |
| [逐子句限制](https://github.com/spore-lang/spore/blob/770ad8a39d4bfdc0a42dc09cff76a6f589e764fc/crates/sporec-typeck/src/dimensions.rs#L178-L201) | `Side` 和实际的 `Cube`。按维度位置排列每个子句中的测试，[Guard](Guard.agda) 证明满足关系保持。 |
| [透明展开](https://github.com/spore-lang/spore/blob/770ad8a39d4bfdc0a42dc09cff76a6f589e764fc/crates/sporec-typeck/src/normalize.rs#L238-L286)、[归约与比较](https://github.com/spore-lang/spore/blob/770ad8a39d4bfdc0a42dc09cff76a6f589e764fc/crates/sporec-typeck/src/normalize.rs#L705-L814) | `Link.Expansion` 和 `Conversion` 对照 `Checker::reduce`。`Comparison` 保留此提交的深度判定，结构比较见下文。 |

后续的结构比较和递归回放对应 [Spore 提交 `721c393`](https://github.com/spore-lang/spore/commit/721c39364ecf83665cf84423ec329f35c528bd05)。

| 检查器步骤 | 对应的证明或核对项 |
| --- | --- |
| [每侧的额度与高度](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/normalize.rs#L727-L820)、[直接比较](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/normalize.rs#L967-L1076) | `Progress.terminates` 给出结构递降的良基关系。`HeadComparison` 按需展开定义，`Bound.sufficient` 和 `covered` 给出两种充分条件。 |
| [局部事实代入](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/normalize.rs#L916-L937)、[代入表](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/core.rs#L34-L59)和[子项复用](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/core.rs#L548-L602) | `Substitute` 和 `Compose` 说明同时代入与连续代入的区别。Rust 在同一次比较、同一张表下只记住代入前后未改变的输入。进入遮蔽变量的作用域时会另做代入。 |
| [读取调用者](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/replay_calls/source.rs#L426-L475)、[核对递归方程与实际比较](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/replay_calls/readback/recursive.rs) | `RecursiveList.Observed` 将原始位置与每次比较的高度、额度、归约结果和见证联系起来。 |
| [提取自调用边](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/termination.rs#L290-L303)、[生成回放](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/replay_calls/mod.rs#L479-L566) | `Flow.accepted` 检查递归调用并导出良基性。`RecursiveKernel.Observed` 用同一份输入重建见证的内核解释。 |

[局部代入测试](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/core.rs#L1268-L1303)把 0、1、2 的例子换成 `x`、`y`、`Int`，还检查了变量遮蔽和弱引用的释放。[双侧递归测试](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/normalize.rs#L1219-L1244)将含 2,048 项的列表绑定到 `xs`，检查 `refl(copy(xs))`。只改变右侧末项就应得到 `type_mismatch`。

[高度表](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/normalize.rs#L1290-L1309)只借用仍存活的原项和弱头，后续步骤的临时节点不写回这张表。终止分析中[释放字段来源](https://github.com/spore-lang/spore/blob/721c39364ecf83665cf84423ec329f35c528bd05/crates/sporec-typeck/src/termination/flow.rs#L803-L819)时仍须保留其他变量引用的尾部。上述内存操作、分段栈和 `let` 的实现由 Rust 测试覆盖，Agda 没有建模这些实现细节。

[ExpressionAudit](ExpressionAudit.agda) 以子项在前的顺序记录每个完整表达式的位置、分类和规范形。包含插入项、结果类型和未使用的参数类型，排除未饱和的构造头。Rust 在同一上下文内逐对比较类型，只在类型相符时比较值。Agda 核对位置表一次，`Between` 可从任意两个普通位置取出转换判定和肯定结论的内核解释。`Type@<0>` 本身另有 `universe` 位置，可用 `Any` 查询。

例如，下面的观察编号取自配套回放生成的 `ObservedCalls.agda`。`audit36` 的位置 8 是补入的 `keep(y)`，31 是整个 `finish` 调用，4 是 `keep(x)`。`audit117` 的位置 19 是 `use_open` 中的 `endpoint` 调用，模块的第 6 号声明给出它的函数体。所有下标从零开始，观察编号随样本顺序变化。

```agda
open import ObservedCalls
open import Cartesian.ExpressionFaces
import Cartesian.CallContext
import Cartesian.ExpressionCore
import Cartesian.ExpressionAudit as A
import Cartesian.ExpressionDefinition as D
import Cartesian.ExpressionModel as Model
import Cartesian.ExpressionKernel as Kernel
import Inference.Conversion as C

computed = A.Audit.Between.accepts audit36 8 31 refl refl (refl , refl)
different = A.Audit.Between.rejects audit36 4 31 refl refl (λ { (_ , ()) })

module Open (X : Code → Set) where
  module O = Model.Open _ context36 X
  open Kernel.InFrame O.frame using (is-type)
  open A.Audit.Between.Kernel.AtType audit36 8 31 refl refl
    O.frame computed (is-type refl) public using (commutes)

module Endpoint = D.Link.Expansion (Links117.unfold-at 19 refl)
  using (implementation; invocation; unfolded; computes)

actual-body : raw Endpoint.implementation ≡ raw Body22.term
actual-body = Decl13At6.at-declaration (Links117.unfold-at 19 refl) refl

delta-law : C._≈_ Endpoint.invocation Endpoint.unfolded
delta-law = Endpoint.computes
```

每次回放都给查询的源码输入命名，可以直接使用原查询的内核定理。沿用上面的导入，`AtEquality.Check.proof` 给出第 37 个查询中由三个不同表达式得到的等式见证。第 45 个查询的条件是 `(i = 1 & j = 0) | i = 0`。令两个维度相同后，第一项不可能成立。`AtWall` 将重新检查所得的结果与原来的第二行比较。`same-tree` 保留整个实参树，`commutes` 允许再代入普通内核变量。

```agda
module AtEquality (X : Code → Set) where
  module O = Model.Open _ context37 X
  open Kernel.InFrame O.frame using (is-type)
  module Check = Compare.Kernel.AtType caller37 lhs37 rhs37 witness37
    O.frame evidence37 (is-type refl) using (proof; commutes)

module AtWall (X : Code → Set) where
  open import Evidence.Decision using (nat?)
  open import Cartesian.Faces using (Dim) renaming (end to endpoint)
  open import Cartesian.CallDefinitions using (module Shape)
  module O = Model.Open _ context45 X
  open Kernel.InFrame O.frame using (is-type)
  module Original = Side.Kernel side45 O.frame evidence45
  module Changed = Original.Recheck {Y = ⊥} nat? (λ _ → var 0) (λ ())
  fresh = Changed.sufficient (λ ())
  at-zero : ℕ +ᵈ ⊥ → Dim ℕ
  at-zero _ = endpoint false
  module Again = Changed.Accepted.AtPoint fresh at-zero (inr refl) (inr refl)
    using (same-tree; module AtPosition)
  open Again public using (same-tree)
  open Again.AtPosition.AtType (Shape.up Shape.here) refl (is-type refl)
    public using (commutes)
```

在[长列表](../../spec/conformance/cases/static/accept/structural-conversion.sp)中，两个列表都有 64 项，只有末项 `keep(y)` 和 `y` 的写法不同。旧判定在深度 48 返回否定，到 65 才能看完整个例子。结构判定可以沿原有列表直接下降，一格就够。把右端最后的 `y` [换成 `x`](../../spec/conformance/cases/static/reject/structural-conversion-distinct.sp) 仍会失败。这里的数字仅描述算法。

继续使用上面的导入。长列表直接调用需要的定理，可以避免实例化 `Between` 的所有子模块。`verified` 从已求值的树判定，`direct` 从请求按需展开，每次取头允许两步，继续比较时每侧一格。两者给出同一对位置的赋型与转换证据，都能用于 `Kernel.AtType`。

```agda
old = A.Audit.Between.retry audit124 196 390 refl refl 48 65 refl refl refl
still-short : A.Audit.Between.Depth.equal audit124 196 390 refl refl 64 ≡ false
still-short = refl
evaluated = A.Audit.Between.verified audit124 196 390 refl refl 1 refl refl
now = A.Audit.Between.direct audit124 196 390 refl refl 2 1 refl refl

module LongList (X : Code → Set) where
  module O = Model.Open _ context124 X
  open Kernel.InFrame O.frame using (is-type)
  open A.Audit.Between.Kernel.AtType audit124 196 390 refl refl
    O.frame now (is-type refl) public using (commutes)

open CopyKernel public using (proof; commutes)
```

### 从递归调用到内核

[`copy`](../../spec/conformance/cases/static/accept/recursive-list-conversion.sp) 接受一个 `List[Int]`。空列表返回空列表，非空列表返回由原首项和 `copy(tail)` 构成的新列表。元素可以是不同位置的开放变量。已知的是列表结构，变量的值仍可由后续代入确定。

[RecursiveList](RecursiveList.agda) 验证每次递归都只接收原尾部。检查器从实际声明提取单输入自调用边。Agda 用大小变化判据复核该边，并证明所有调用都满足递减约束。同时，展开后的记录与原调用等高，递归调用严格更矮。这个事实从另一条路径给出良基性，`Flow.agrees` 证明两条路径的计算结果一致。`Compare.covers` 和 `Both.covers` 证明对任意两个已知的有限列表，无论一边还是两边递归重建，每次取头只需一条方程，每侧只需从一格开始。

回放从解析树和已检查的调用者分别读取位置。测试构建在 `Checker::conv` 内记录每次比较的输入、弱头归约结果和两侧额度。下一次的输入必须正好是这次得到的递归调用与右侧尾部。Agda 从同一份位置序列核对高度、额度、结果、左右端点和 `refl` 的实参。64 项的例子包含对空列表的最后一次比较，共 65 步。左侧额度从 48 降至 1 后保持为 1，右侧始终为 48。[反例](../../spec/conformance/cases/static/reject/recursive-list-conversion-distinct.sp) 要求错误落在见证上。失败时没有可读取的完整调用者，Rust 单独重检原声明，Agda 从源码端点反驳这次自反性检查。

[RecursiveKernel](RecursiveKernel.agda) 复用调用者的参数位置和现有列表消去规则。上面的 `CopyKernel.proof` 给出任意后续内核代入下该见证的解释，`commutes` 证明代入与列表归纳的次序不影响结果。这里得到的是模型中的相等，没有从模型相等反推内核的判断相等。

**这条回放的边界。** 一般证明要求给出定义方程和可达调用的终止证据。上述调用者要求唯一解析的纯一阶调用、已确定的层级及受支持的依赖声明。无环定义导出投影或空列表，递归例子核对两条列表方程和比较额度。侧面限于一个源码条件和路径投影给出的期望类型。Rust 可先认出相同语法。Agda 的普通树还会把读取名字或刚性应用记录为请求，头展开的计数单位与 Rust 的内部步数不同。两者无需在耗尽位置一致。

### 模式匹配与高阶递归

[更新列表首项](../../spec/conformance/cases/static/accept/recursive-callback-list-motive.sp)把两个问题放在一个调用者里。`repeat` 递归地转发回调，返回一个函数。`update` 对非空列表的首项调用这个函数，`replace` 直接填入新值。两边都保留尾部。证明按原列表匹配，每一臂给出 `refl`。若把非空分支的见证[改成单元素列表](../../spec/conformance/cases/static/reject/recursive-callback-list-dropped-tail.sp)，长度为二时就会失败。

[Replay](../Inference/Program/Replay.agda) 读取解析树和检查后定义共同确定的程序、直接调用边及一个 `Id` 目标。Rust 测试构建从每份源码生成单独的 Agda 模块，再把完整清单依次写入 `ObservedPrograms/Batch*.agda`。分批检查可在每批结束时释放已展开的声明。最后由 `ObservedPrograms.agda` 按原序导入所有模块。Agda 从程序重建下列推导。

| 规则 | 证明如何对照实现 |
| --- | --- |
| [S-match](../../spec/semantics.md#s-match) | [Patterns](../Inference/Program/Patterns.agda) 的同一份模式推导给出依序绑定的变量、下降关系和覆盖矩阵。[Check](../Inference/Program/Check.agda) 检查所有臂，只用无守卫的臂证明穷尽。[Agreement](../Inference/Program/Agreement.agda) 把矩阵判定与实际取出的字段对应起来。 |
| [S-termination](../../spec/semantics.md#s-termination) | [Flow](../Inference/Program/Flow.agda) 逐个实参核对来源，验证每次调用的矩阵。[Rank](../Inference/Program/Rank.agda) 从有类型的子结构构造良基关系。[树的函数字段](../../spec/conformance/cases/static/accept/recursive-tree-branch-result.sp)只在提供相关实参并得到两次调用的结果后产生子树，允许各子树没有共同的有限高度上界。 |
| [S-app](../../spec/semantics.md#s-app) | [Fundamental](../Inference/Program/Fundamental.agda) 在两个相关环境中同时求值。函数必须对任意相关实参给出相关结果，递归调用须使用已经验证的下降证据。恒等映射给出单个程序的全性。另一个实例逐定义核对[精确转发与直接传递](../../spec/conformance/cases/static/accept/recursive-callback-forwarding.sp)的对应关系。 |
| [S-eq-refl](../../spec/semantics.md#s-eq-refl) | [Conversion](../Inference/Program/Conversion.agda) 复用已有的定义展开与头比较。[Simulation](../Inference/Program/Simulation.agda) 从严格求值推导构造按需取头的推导。回放按同一次取头的顺序核对请求的定义体和守卫成功后选中的臂，再核对读出的值及两个端点与见证实参的三组比较。 |

在函数体内，直接调用的实参可以提供下降证据。若把同组中的[具名函数](../../spec/conformance/cases/static/accept/recursive-named-callback.sp)作为值传出，还不知道回调将收到什么实参。[Typing.acquire](../Inference/Program/Typing.agda) 要求调用图中有一条不依赖任何参数下降的边，随后按同一个基本定理证明它适用于任意相关实参。

例如，[函数列表](../../spec/conformance/cases/static/accept/recursive-list-of-functions.sp)中的函数可以忽略实参。严格求值可能多访问一次递归分支，所以回放记录按需推导中的展开和选臂顺序。[带多个字段的构造子](../../spec/conformance/cases/static/accept/match-multi-case-fields.sp)中，第一个子模式失败会跳过后面的字段。`...` 省略的字段也不会被取头，写出 `_` 则会。若在开放整数上[无法判定首个字面量测试](../../spec/conformance/cases/static/reject/match-blocked-before-default.sp)，不能跳到兜底臂。搜索额度不足也不能证明不可转换。

#### 代入后都相等，为什么开放项仍可能卡住

下面两个函数都用一条记录模式匹配列表，命中时返回 `1`，否则返回 `2`。只交换两个字段的书写顺序，考察输入 `[x, 1]`。

| 先测试的字段 | 保留中性变量 `x` | 给 `x` 代入任意整数 |
| --- | --- | --- |
| [先看尾部](../../spec/conformance/cases/static/accept/match-tail-before-open-head.sp) | 尾部 `[1]` 不是空列表，直接回退到 `2` | 返回 `2` |
| [先看首项](../../spec/conformance/cases/static/reject/match-open-head-before-tail.sp) | 无法判定 `x` 是否等于 `0`，停在第一条模式 | 非零时首项测试失败，零时尾部测试失败，都返回 `2` |

回放在第二个例子上同时证明 `Test.Pointwise` 和 `¬ Test.Claim`。[Family.Sound.pointwise](../Inference/Program/Family.agda) 从符号输入的穷尽划分得到任意有类型实参下的两次转换。[Replay.blocked-left](../Inference/Program/Replay.agda) 用开放项的停滞推导反驳它与可读数据的转换。即使全部实例都能通过，也不能据此让原来的开放 `refl(2)` 通过。

绑定和测试都按源码顺序进行。覆盖矩阵和重建的值仍按声明顺序排列。[倒序绑定](../../spec/conformance/cases/static/accept/match-reversed-field-bindings.sp)依次引入 `z`、`y`、`x`，函数体按 `[x, y, z]` 读回。匹配[转发回调的递归函数](../../spec/conformance/cases/static/accept/recursive-reversed-field-forwarding.sp)时，先绑定的尾部仍对应原输入的严格子结构。[拆分首项与尾部](../../spec/conformance/cases/static/accept/match-reversed-list-motive.sp)在两个分支中分别构造列表和整数的有序对，用这两个分量重建 `Id` 见证。

[交错取字段](../../spec/conformance/cases/static/accept/match-interleaved-callback.sp)先取第三个字段里的函数，再取第一个字段里的整数，最后依次测试列表和布尔值。[Fields](../Inference/Program/Fields.agda)每次取一个字段，保留其余字段的相对次序。[Routing](../Inference/Program/Routing.agda)证明两边的测试结果与声明顺序下的覆盖矩阵一致。重新打包剩余字段保留各自的下降来源，不能凭空取得递归许可。跳过的字段仍可延迟求值。第三个输入的列表为空，归约不会再执行 `test(false)`。

#### 记录作为开放输入

[递归转发与记录匹配](../../spec/conformance/cases/static/accept/recursive-record-motive.sp)的输入是任意 `Packet`。两端的函数分别转发零次和一次。若 `items` 至少有两项且 `enabled` 为真，两端都取 `left`。其他批次取 `backup`，缺失的记录返回零。定义体和证明按不同次序绑定字段。

[Literals](../Inference/Program/Literals.agda)从定义组和查询的模式收集整数测试与构造深度。[Partition](../Inference/Program/Partition.agda)按这些测试划分输入，独立字段不消耗额外深度。这个例子需要识别外层构造子和两层列表。分解到第二项后，尾部仍是任意列表。深度只用于搜索，找到的证明适用于所有满足类型的实参。

把最后一个非空分支的[见证改成 `backup`](../../spec/conformance/cases/static/reject/recursive-record-motive-wrong-field.sp)，虽然字段同为整数，结果却可能不同。例如 `left = 2`、`backup = 3`、`items = [0, 1]`、`enabled = true` 时，两端都是 `2`，见证是 `3`。回放分别核对编译器的取头结果与 Agda 重建的反例。

#### 两个转发版本如何共用一个证明

在 [`down`](../../spec/conformance/cases/static/accept/recursive-callback-forwarding.sp) 中，`y => use(y)` 和 `use` 的来源信息可以不同。[Preservation](../Inference/Program/Preservation.agda) 沿同一份赋型推导重新计算来源，保留局部变量的类型、顺序和覆盖矩阵。对重定向后的函数体，`typed-body` 使用目标定义自己的调用边。对调用者，`retyped` 分别给出左端点、右端点和 `refl` 实参的推导。

[Decision](../Inference/Program/Decision.agda) 从同一个基本定理得到数据结果的双向转换保义。对使用整数槽位的调用者，[ProgramKernel](ProgramKernel.agda) 的 `Realize.Redirect.commutes` 进一步证明，每次内核代入后，改写的三个表达式仍分别求出原来三个内核项所表示的值。对应关系要求参数类型、次序和改写后的定义体一致。这里没有添加函数判等规则。

#### 为什么可以对同一个回调调用两次

把递归分支改成 [`down(k, x => use(use(x)))`](../../spec/conformance/cases/static/accept/recursive-callback-composition.sp)。令 `use` 为布尔取反，`n` 为一。到了零分支，程序对 `true` 取反两次，得到 `true`。如果直接把包装函数换成 `use`，就会得到 [`false`](../../spec/conformance/cases/static/reject/recursive-callback-contracted.sp)。终止性允许这两个调用，转换判定仍须保留它们。

| 调用 | 显式第一实参 | 被调用的函数 |
| --- | --- | --- |
| `down(k, …)` | `k` 是 `n` 的严格子结构 | 递归定义本身 |
| 内层 `use(x)` | 原值 | 闭包创建时保存的函数 |
| 外层 `use(use(x))` | 未知 | 同一个保存的函数 |

[Rank](../Inference/Program/Rank.agda) 用同一个严格子结构关系解释两类下降。`saved` 只连接闭包及其环境内的值，不能接到显式参数的投影上。`callee-accessible` 对任意有限的闭包环境构造可达性证明。[原地递归](../../spec/conformance/cases/static/reject/recursive-callback-forwarding-no-descent.sp)仍缺少 `n` 的下降证据。

[Capture](../Inference/Program/Capture.agda) 从函数体的赋型推导找回每次局部调用，按顺序核对检查器给出的捕获位置。进入闭包后增加的形参、`let` 和模式绑定只影响当前读取的位置。[两个同类型的回调](../../spec/conformance/cases/static/accept/recursive-callback-exchange.sp)分别在不同的绑定深度使用，交换位置会使核对失败。`strictCalls` 给出实际形参、对应的调用推导和任意后续代入下的下降证据。

验证定义组终止后，`Verified.Total.meaning` 将同一基本定理用于这次调用。对外层的 `use`，`operands` 先给出内层在两个相关环境中求得的一对相关值，再给出任意后续代入下的两次求值。这样就能把内层结果作为外层调用的实参，而无须假设这个结果比 `x` 小。`contextual` 证明返回数据的调用在同时代入、接上相同的后续调用后仍可转换。

回放还读取流求解后的递归分量。对于由一元闭包调用保存的形参而形成的环，检查器可能把几处调用合成一条边。`Capture.Analysis.Edge` 保留一个矩阵和一组非空的候选来源。每个来源都需要自己的 `strictCalls` 证明，并从赋型推导重建矩阵的四个格子。若直接传入当前闭包的形参，第一格为原值。在 `let y = right(x); left(y)` 中，两个实参都可能写成第零个局部变量。调用 `left` 时，原来的 `x` 已移到第一号槽位，`y` 与它的大小关系未知。

`Cycle.applies` 从环境取出原参数和保存的回调。给定该次实参求值，它在任意后续代入下同时给出进入回调的归约前缀和这条矩阵边要求的下降。`Cycle.well-founded` 与具名函数共用同一套大小变化判定。候选来源按调用者和矩阵配对。闭包的目标集合、分量划分和源码投影仍由 Rust 提供。

#### 连续两次调用才能看出的下降

[交织两个列表](../../spec/conformance/cases/static/accept/recursive-alternating-lists.sp)的递归分支调用 `weave(ys, tail, t => use(t))`。第一步将原来的 `ys` 放到第一格，把 `xs` 的尾部放到第二格。下一步只要还能递归，两个列表都比两步前在原位置的列表短。

| 调用者的参数 | 下一次的第一格 | 下一次的第二格 | 两次后的原位置 |
| --- | --- | --- | --- |
| `xs` | 未知 | 严格变小 | 严格变小 |
| `ys` | 原值 | 未知 | 严格变小 |

矩阵的行是调用者，列是被调用者。表中省略了回调。它和列表一样参与赋型、求值和矩阵核对。每次复合必须经过同一个中间位置。若把下一步改为 [`reset([x], tail)`](../../spec/conformance/cases/static/reject/recursive-reset-loses-descent.sp)，第二格虽然收到了较短的尾部，却不参与下一次下降。矩阵的平方失去所有已知关系。[单纯交换两个列表](../../spec/conformance/cases/static/reject/recursive-alternating-no-descent.sp)的平方则只保留原值。

- [Telescope](../Inference/Program/Telescope.agda) 证明，按源码顺序求值全部实参，再按绑定顺序进入函数体，与逐次应用得到的机器执行一致。投影按组内最大参数个数补未知格。[相互递归的树遍历](../../spec/conformance/cases/static/accept/recursive-mutual-tree-slots.sp)将第一格的树传到另一个函数的第三格，再通过给定方向的分支函数取得子树。
- 零参数调用也会请求展开。[Machine](../Inference/Program/Machine.agda) 的 `call-zero` 以空环境进入定义体。若客户端无权展开，[两个不同局部环境里的同一个私有调用](../../spec/conformance/cases/static/accept/conversion-nullary-opaque.sp)仍停在同一个头上。它不捕获调用者的局部变量。[直接递归](../../spec/conformance/cases/static/reject/recursive-nullary-self.sp)和[相互递归](../../spec/conformance/cases/static/reject/recursive-nullary-mutual.sp)的循环没有可以严格下降的参数。
- [Patterns.project](../Inference/Program/Patterns.agda) 区分原输入的子结构和程序自行装入的字段。[解构刚保存的元组](../../spec/conformance/cases/static/accept/recursive-destructured-list.sp)只能取回字段原有的来源。[原样传回列表](../../spec/conformance/cases/static/reject/recursive-destructuring-no-descent.sp)不算下降。继续匹配并取尾部才算。
- [Saturation](../Data/Saturation.agda) 从直接调用出发，每步补入一条尚未记录的复合路径。函数名和矩阵的组合有限。[Enumeration.distinct](../Data/Enumeration.agda) 排除了无穷多次不同的发现。`complete` 给出包含全部直接边且对复合封闭的最小表。`decide` 复用 [CheckClosure](../Data/CheckClosure.agda) 的幂等自环判定，决定这张调用图是否存在大小变化证书。
- [Structural](../Data/Structural.agda) 对任意传递的严格子结构关系证明良基性。先将重复同一张矩阵的调用分块，直到得到幂等幂，再用 [Descending](../Data/Descending.agda) 合并有限种矩阵和函数名。每个实参只需给出可达性证明，无需指定数值高度。
- 对失败的终止检查，回放必须找回实际报告的矩阵，确认它幂等且没有严格对角线。`Least.least` 证明每个包含直接调用且对复合封闭的表都含有这条路径。`Loop.refute` 因此排除了任何满足上述条件的证书。只有直接自环没有严格关系时，回放还用常值赋值反驳投影关系的良基性。搜索超限不能给出这些证据。

#### 分支动机与后续代入

[Returns](../Inference/Program/Returns.agda) 记录每个末端应用的路径、操作数及是否再次进入同一声明。直接返回 `Id` 时检查 `refl(t)`，返回 `C(i)` 时检查 `k(t)`，其中 `k : (x : A) -> C(x)`。例如[把匹配放进参数](../../spec/conformance/cases/static/accept/match-inside-index.sp)只产生一个应用位置。写成 `if b { k(false) } else { k(true) }` 才有两个位置。

[Arms](../Inference/Program/Arms.agda) 除按序检查整棵树外，还逐层选出每个臂，保留其守卫、原作用域和失败后的回退路径。这样[被遮住的错误见证](../../spec/conformance/cases/static/reject/match-shadowed-wrong-witness.sp)也会被检查。检查兜底臂时保留先前无守卫字面量的排除事实。`_` 和 [`let rest`](../../spec/conformance/cases/static/accept/match-residual-literal-motive.sp) 获得相同的排除事实，后者还将剩余的值绑定到 `rest`。[带守卫的模式](../../spec/conformance/cases/static/reject/match-guarded-literal-residual.sp)失败时不能推出该事实。

单独暴露一个臂时，先在新顺序下复用原来的赋型和转换构造。若需要分情况，[Guarded](../Inference/Program/Guarded.agda) 沿测试推导拆分输入或已求值的结果。[Partition](../Inference/Program/Partition.agda) 先按构造子拆分，在嵌套分支的最后一次测试后多查看一层。独立字段使用不同变量，未展开的尾部可以代入任意长度的列表，整数先保持任意。若需要区分，再按出现的测试及其余值划分。[Family](../Inference/Program/Family.agda) 证明每个相关输入都是某个符号输入的实例，成功的归约沿[同时代入](../Inference/Program/Substitution.agda)保持。因此 `all-inputs` 不限制输入长度或执行步数。`branch-body` 将结果传给模式和守卫成功后实际进入的臂体。反驳时优先复用实际探针中的反例，若探针均通过则独立搜索。两者都必须给出有类型的具体输入、三次执行和不相容的转换结果。[把第二项写死成 1](../../spec/conformance/cases/static/reject/match-nested-motive-constant-second.sp)恰好通过四个使用递增列表的探针。独立搜索得到列表 `[1, 0]` 与默认值 `1`，两端都返回 `0`，见证却给出 `1`。

同一个[元组参数](../../spec/conformance/cases/static/accept/match-pair-motive.sp)可以同时包含布尔分量和列表。模式逐层确定各个分量，再把整个元组代回动机。即使[两个分量都是列表](../../spec/conformance/cases/static/reject/match-pair-fields-distinct.sp)，它们的首项也是独立变量。两个位置都填入同一个样本列表时，用第二个首项代替第一个会漏过检查。分别填入 `[1]` 和 `[0]` 就能区分它们。

#### 从分支环境重建被匹配的值

在 `match p { (let x, _) => … }` 中，分支环境只有 `x` 这一个新名字。要重建 `p`，还需保留原来的第二个分量。[Refinement.restore](../Inference/Program/Refinement.agda) 按字段顺序分别读取绑定值和未绑定的投影。字面量与构造子直接取自模式。结果同时给出两个序列各自剩余的部分，因此嵌套模式不能拿走相邻字段或外层调用者的变量。

[Agreement.agree](../Inference/Program/Agreement.agda) 从同一次模式赋型推导得到两个相关环境中的分支选择和带下降证据的绑定。`Refinement.recover` 只要求模式测试成功，所以普通分支、守卫和仍含未知量的开放比较都能用它重建被匹配的值。`Equation.enter` 证明，后续同时代入后重新测试仍得到代入后的绑定，重建得到代入后的原值，外层环境保持完整。重建使用纯求值给出的值，未增加对省略字段的求值要求。它没有证明 Rust 检查器中局部等式的存储方式或运行时读操作可以重复执行。

普通解构 `let` 按 [S-match](../../spec/semantics.md#s-match) 进入单臂匹配。[交换绑定名字的例子](../../spec/conformance/cases/static/accept/match-let-bound-pair.sp)先保存 `(left, right)`，再按 `(let right, let left)` 解构。新名字 `right` 取得原来的左分量，所以 `refl(right)` 成立。[换成 `refl(left)`](../../spec/conformance/cases/static/reject/match-let-shadowed-component.sp) 时，检查必须在两个局部定义和一次解构之后找出错误分量。

#### 从源码检查到实际进入的分支

[Replay.Typed](../Inference/Program/Replay.agda) 保存同一组定义的赋型、终止证据、两个端点和见证的推导。[Opening.Collect](../Inference/Program/Opening.agda) 沿这份推导进入局部定义、分支和守卫。每个叶子保留自己的 `Has` 推导。[Delivery.Collected.exact](../Inference/Program/Delivery.agda) 证明收集到的路径和操作数与源码一一按序对应，包含被遮住的分支。

[Frames](../Inference/Program/Frames.agda) 同时维护原参数和词法环境。新绑定加在环境前面。`Retains` 和 `Leaf.caller-related` 从相关的局部环境恢复相关的原参数。端点使用这些原参数，操作数还可以使用分支新绑定的名字。

遇到 `match trim(xs)`，递归调用未必能在开放环境中返回构造子。[Facts](../Inference/Program/Facts.agda) 记录这次计算及其结果槽位。[Skeleton](../Inference/Program/Skeleton.agda) 给每个字段分配位置，包括未绑定的字段。[Factor](../Inference/Program/Factor.agda) 证明，每次实际测试成功都能给出细化后的代入，同时恢复原有槽位。已有等式随细化一起代入，使用时仍须匹配完整的计算和作用域。

[三次检查递归结果](../../spec/conformance/cases/static/accept/match-recursive-guard-fields.sp)中，令 `xs = [0, 2, 0, 5, 9]`，两个开关都开启。`trim` 去掉开头的零，第一次得到尾部 `[0, 5, 9]`，第二次绑定 `y = 5`，第三次绑定 `z = 9`。目标是 `C(5)`。[交给回调的参数换成 `z`](../../spec/conformance/cases/static/reject/match-recursive-guard-other-field.sp) 就会在同一位置被拒绝。守卫失败时，后一个臂从这次匹配原来的环境重新开始。

[受守卫约束的递归回调](../../spec/conformance/cases/static/accept/recursive-guard-motive.sp)把 `enabled` 和 `tail` 组成元组。检查元组时依次细化已有分量，第二个测试沿用第一个测试得到的代入。守卫成功时，回调取出尾部首项 `y`。回退臂可以重新绑定名字。普通布尔模式失败时可知剩下的布尔值，带守卫的模式失败时不能这样推断。[证明漏掉开关条件](../../spec/conformance/cases/static/reject/recursive-guard-missing-condition.sp)时，列表 `[1, 0]` 和关闭的开关给出具体反例。两端取第一项 `1`，见证取第二项 `0`。

[把列表保存到局部变量再装入元组](../../spec/conformance/cases/static/accept/match-shared-list-alias.sp)沿用原列表的槽位。把两个同类型的列表[交换位置](../../spec/conformance/cases/static/reject/match-shared-list-alias-swapped.sp)时，若只给两边相同的列表，四个探针都看不出错误。分别取空列表和 `[1]` 就能区分它们。

[先检查开关](../../spec/conformance/cases/static/accept/match-open-record-enabled-first.sp)和[先检查列表](../../spec/conformance/cases/static/reject/match-open-record-items-first.sp)只调整了 `result` 的字段测试顺序。证明的第二臂只知道 `enabled = false`。先检查开关就能跳过这一行，归约到 `2`。先检查 `items` 会卡住，因为还不知道列表是否非空。给出任意具体列表，计算都返回 `2`。因此即使所有分支在所有具体输入上都成立，也推不出原作用域中的转换。

[Arms.For.Client.Checked](../Inference/Program/Arms.agda) 只要求收集成功和每个位置的开放转换。对任意相关输入，`Delivery.Selected` 给出真实执行选中的位置、绑定和操作数求值。`Opening.Evidence.Reached.required` 从该执行恢复所用的等式和终止证据。`Sound.all-inputs` 据此得到三个计算的共同结果。这里不需要逐臂换序、列举输入或给定运行深度。

`Return.build` 从指标转换构造整个 `C(i, p₀, …)` 或 `Id` 的转换。`Return.recover` 在族仍为自由变量时从刚性应用中恢复指标。`Return.substitute` 只沿正向保留转换。代入常值族后不能再由结果相等推出指标相等。

拒绝时，`Prefix` 保存先前各臂的成功证明和第一处失败的反证。回放核对源码路径、各个已访问位置的局部类型序列、比较结果和报错位置。构造不出作用域或耗尽步数都不给出反证。

[Exposure](../Inference/Program/Exposure.agda) 从同一棵返回树得到要检查的分支。每层将指定的模式、守卫和正文一起移动。若选中的是通配或绑定模式，前面不带守卫的整数与布尔字面量测试仍在它之前。其余分支按原来的相对顺序重试。例如，选中第 3 行，前面只有第 1 行是这样的字面量测试，五行的顺序就从 `[0, 1, 2, 3, 4]` 变为 `[1, 3, 0, 2, 4]`，编号从 0 开始。

`reorders` 证明整棵树的变化可以分解为相邻分支的交换。用同一份交换推导重排各层的原始行号，`Branch.row-order` 就能与 Rust 实际重排的行号逐层比较。第一个候选若就是原树，`member` 直接复用它在检查表中的位置。这样不会重试同一条守卫两次，也不会漏掉该位置的证明义务。

[外层和内层重复同一个守卫](../../spec/conformance/cases/static/accept/match-private-repeated-guard.sp)时，`flags.test(b)` 通过私有递归函数计算 `any([false, b])`。当 `b = true`，外层先成功。把[内层返回值改成 `k(false)`](../../spec/conformance/cases/static/reject/match-private-shadowed-result.sp) 后，整棵树仍然对每个输入返回正确的指标。检查器会在路径 `[1, 0]` 拒绝这个调用。把该臂移到前面以后，同一个 `true` 就能区分两个程序。

`Branch.ProbeAt` 要求在原来的模块权限下解释移到前面的那个见证。传入原树的赋型推导会使见证对不上。`Branch.separates` 使用反例所带的实际输入，给出原树的结果，并证明暴露的分支在这个输入上不可能得到该结果。它不把调换后的反例当成原树的运行轨迹。

#### 递归调用也可以是分支的结果

以[递归返回依赖结果](../../spec/conformance/cases/static/accept/recursive-dependent-arguments.sp)为例。令 `i = latest(xs, seed)`，已有 `p: B(i)` 和 `q: D(i, p)`，要返回 `C(i, p, q)`。空列表分支调用 `k(seed, p, q)`。非空分支把 `tail` 和头元素 `x` 传给同一个函数，直接使用这次调用的结果。

1. [Opening](../Inference/Program/Opening.agda) 的 `Parameters` 顺序核对 `B`、`D` 和 `C` 三个应用的参数前缀。检查器从实际推得的类型中读出族与字段的位置。去掉公共指标后，前缀依次是 `[]`、`[0]`、`[0, 1]`。Agda 由字段数重建顺序，即使三次比较都成功，也不能互换最后两个字段。若[保留旧种子](../../spec/conformance/cases/static/reject/recursive-dependent-wrong-seed.sp)，日志在第二臂检查 `p` 时停止。若[第一臂就失败](../../spec/conformance/cases/static/reject/recursive-dependent-first-argument.sp)，后续递归调用只保留源码位置，`deferred` 不能证明调用合法或执行完成。
2. [Reentry](../Inference/Program/Reentry.agda) 重新检查递归实参的类型和运行，证明该位置的指标与把实参同时代入声明所得的指标一致。即使[参数不出现在结果中](../../spec/conformance/cases/static/accept/recursive-index-suspended-argument.sp)，仍需验证。若[返回类型中另有同名绑定](../../spec/conformance/cases/static/accept/recursive-index-guarded-substitution.sp)，代入只替换对应的形参。
3. [Iteration](../Inference/Program/Iteration.agda) 按检查器记录的矩阵验证每次转移。原样传递的字段和回调占据各自的位置，不能给出严格下降。每个 `Jump` 保留实际选中的位置、实参求值、下降关系和指标等式。`Verified.terminates` 沿该关系作良基归纳，得到以真实末端应用结束的 `Trace`。普通分支用 `immediate` 直接完成。两种推导都交给 `Client.Certified`。
4. 对[两个端点不同的递归证明](../../spec/conformance/cases/static/accept/recursive-id-reordered-inputs.sp)，[Identity](../Inference/Program/Identity.agda) 在同一位置分别检查两边。左端沿实参前进，`Execution.Equation` 沿同一条执行轨迹把右端的结果传回调用者。两端最终落在同一次 `refl` 上。只要[右端传错参数](../../spec/conformance/cases/static/reject/recursive-id-wrong-right.sp)，检查就失败。

[SourcePath](../Inference/Program/SourcePath.agda) 在原有的选择推导中保留分支编号。每一步都能在任意后续栈中还原成程序机的执行。即使两个位置的操作数和局部绑定完全相同，`determined` 仍能从同一个起点推出它们选中的位置一致。比如[重复守卫](../../spec/conformance/cases/static/accept/match-private-repeated-guard.sp)中的两个 `k(b)`，输入 `true` 时选中 `[0]`，输入 `false` 时选中 `[1, 1]`。

[CallTrace](../Inference/Program/CallTrace.agda) 把这样的选择接成一条有限的调用序列。每个位置都核对当前声明的两个端点和实际操作数。跨调用时还要按这次传入的族解释下一个指标。只有递归位置能转到下一次调用，下一组实参必须在当前绑定下求出。最后一个位置必须是直接应用或 `refl`。`determined` 说明初始实参相同的两条成功序列逐项一致，无需先假定最终值相同。`Later.replay-all` 给出为机器槽位赋值后的执行。`same-calls` 和 `same-sites` 将任意这样的执行与原序列比较，实参和局部环境逐项代入，位置保持不变。

[转交两个依赖参数的递归](../../spec/conformance/cases/static/accept/recursive-dependent-open-helper.sp)中，输入 `[8, 5, 7, 1]` 和种子 `0` 时，外层守卫先失败，位置 `[2]` 传入 `[5, 7, 1]` 和 `8`。下次走 `[0, 0]`，传入 `[1]` 和 `7`。最后才在 `[0, 1]` 调用 `k`。在任意内核代入下，`Selected.Along` 从每次调用保留的推导恢复调用者、局部赋型和指标等式。`readback` 证明按顺序读回的全部调用者重新编码后与程序机上的实参逐项一致，各次指标也都与起点相同。这里三次指标都是 `1`，转交的 `p`、`q` 和 `k` 始终相同。

#### 递归改变依赖参数时如何检查返回类型

在[同时更换字段和回调](../../spec/conformance/cases/static/accept/recursive-dependent-substitution.sp)的例子中，调用者要求返回 `C(i, change(i, p), move(i, p, q))`。令 `p′ = change(i, p)`，`q′ = move(i, p, q)`。递归调用传入 `p′`、`q′`，又把 `change` 和 `move` 改成取回输入的函数。因此下一次调用要求的返回类型归约为 `C(i, p′, q′)`。此时 `read` 正好可以充当新的 `k`。

[Operands](../Inference/Program/Operands.agda) 把首指标和同一指标下的依赖参数分开。数据机确定首指标。字段按顺序依赖前缀，函数可接受任意长度的前缀，其返回类型可使用前面声明的函数。结果族也可只取一段前缀。每个函数体有自己的形参位置。`Transfers.Header` 先检查这份声明，再由 [`Site.decide`](../Inference/Program/Transfers.agda) 依次检查字段、函数和整个返回类型。沿用原参数是这套判断中的恒等代入。

| 对上例只做一处改动 | 第一个无法通过的检查 |
| --- | --- |
| [保留旧 `q`](../../spec/conformance/cases/static/reject/recursive-dependent-stale-field.sp) | 第 2 项需要 `D(i, p′)`，旧项只有 `D(i, p)`。 |
| [保留旧 `move`](../../spec/conformance/cases/static/reject/recursive-dependent-stale-operation.sp) | 第 4 项的返回类型必须使用新的 `change`。 |
| [保留旧 `k`](../../spec/conformance/cases/static/reject/recursive-dependent-stale-callback.sp) | 第 6 项的返回类型必须同时使用新的 `change` 和 `move`。 |
| [仍传 `p, q`](../../spec/conformance/cases/static/reject/recursive-dependent-stale-result.sp) | 6 项均通过，整次调用却返回 `C(i, p, q)`。 |

表中从 1 开始计数，跳过开头的数据参数。[Returns.Suffix](../Inference/Program/Returns.agda) 使用从 0 开始的位置，与检查器在首次失败前实际访问的顺序核对。`refute` 排除同一份返回树和声明的赋型推导。`operand-at` 表示显式参数或结果，`family-at` 单独定位类型族。若把 `D` 换成新族却[直接传入旧 `C`](../../spec/conformance/cases/static/reject/recursive-dependent-stale-family.sp)，第三个类型族的参数域已不匹配。`preparing` 只记录源码写出的替换，不能用于递归。`Suffix.no-arguments` 排除在这个类型族组合之后补入任何字段和函数的可能。耗尽比较步数、读不到源码或缺少观察都不产生反证。

[改变隐式类型族](../../spec/conformance/cases/static/accept/recursive-dependent-pullback-telescope.sp)时，传入 `x` 把被调用者的原始指标换成 `x`，而 `i => B(seed)` 把 `B` 的应用固定在调用者的 `seed`。所有后续族的参数域也一起变化。`CallTrace.Chain` 分别保留两次计算得到的指标，验证按这次调用选取的族再读回的指标。普通调用仍要证明两个指标相同。`Id` 的端点证明只使用普通调用。

[只更换中间的类型族](../../spec/conformance/cases/static/accept/recursive-dependent-mixed-families.sp)时，`B` 和 `C` 仍按原名传递，`D′(i, a) = D(i, change(i, a))`。于是 `p` 和只接收 `B(i)` 的 `change` 都能沿用。旧回调依然返回 `C(i)`，但[直接传入它](../../spec/conformance/cases/static/reject/recursive-dependent-stale-domain.sp)会失败。新回调必须对所有 `b: D′(i, a)` 成立，可写为 `(i, a, b) => k(i, change(i, a), b)`。具名函数和函数体都在同一组新变量上检查。

[结果族也变化](../../spec/conformance/cases/static/accept/recursive-dependent-reindex.sp)时，`C′(i, a, b) = C(i, change(i, a), b)` 还要用到已经变化的 `D′`。在递归调用处传入 `move(i, p, q)` 才能满足这个依赖，[传入旧值](../../spec/conformance/cases/static/reject/recursive-dependent-reindex-prefix.sp)会在检查回调前失败。[固定首指标](../../spec/conformance/cases/static/accept/recursive-dependent-reindex-captured.sp)后，族和函数还可以引用外层字段。`O.saved 0` 指外层的 `p`，`O.arg 0` 指内层新绑定的 `a`。[把外层字段误换成内层形参](../../spec/conformance/cases/static/reject/recursive-dependent-rebound-fields.sp)时，检查在函数体内停止。

[OperandSoundness](../Inference/Program/OperandSoundness.agda) 只对初始字段和函数要求赋型。`Step.accepts` 从一次源码代入构造下一次的赋型，直接转交结果时，`Step.converts` 证明代入后返回类型的参数序列相同。`Step.reindexes` 对每个族的任意合法输入前缀给出原来的赋型，包含最终结果不使用的族。`AtStep.domains` 把这些映射依次复合到指定的访问位置。[Invocation](../Inference/Program/Invocation.agda) 沿 `CallTrace` 中实际选取的路径做归纳。以自由表达式为值，得到展开后源码的赋型推导。对任意层级的值和依赖关系，`Applied.With.from-source` 直接把初始实参代入这份推导，`preserves` 则沿每次实际调用传递赋型。两条推导的目标类型相同。`Applied.With.computes` 证明解释这份源码与逐次传入新字段和函数得到同一个值。即使[多次组合回调](../../spec/conformance/cases/static/accept/recursive-dependent-composition.sp)，同一分支的不同访问也有各自的字段、函数与余下计算。不更换任何参数时，这条证明特化到恒等代入，另可得到 `WithFields` 对原回调的逐字段结论。[OperandSubstitution](../Inference/Program/OperandSubstitution.agda) 逐个实参证明进一步代入保持这些结果，允许把多个位置映到同一值。

#### 子结果参与后续依赖计算

[逐层构造证据](../../spec/conformance/cases/static/accept/recursive-return-chain.sp)时，子调用给出 `y: C(n, p)`。接着用 `d = prove(n, p, y)` 构造 `e: E(n, p, y, d)`。最后一行 `step(n, p, y, prove(n, p, y), e)` 把同一个 `d` 写成展开式。`Post.Sequence` 逐行检查这些局部定义。转换时只展开已检查的绑定，保留代表子结果的自由变量。于是 `d` 和它的定义可以互换，但[另一个同类型的值](../../spec/conformance/cases/static/reject/recursive-return-stale-index.sp)不能代替 `e` 的最后一个指标。

- `Step.specializes` 算出子目标。以[交换回调](../../spec/conformance/cases/static/accept/recursive-return-changed-motive.sp)为例，子目标是 `C(n, next(n))`，分支目标是 `C(n, first(n))`。`Step.restore` 利用调用者保存的字段和函数，逐行解释余下的计算，把任意合格的子结果变成分支结果。[直接返回 `y`](../../spec/conformance/cases/static/reject/recursive-return-final.sp) 会失败。
- [子调用嵌在实参里](../../spec/conformance/cases/static/accept/recursive-return-inline.sp)时，`Positions.inside` 在第一条表达式中保留它的唯一位置。用 `let y = …` 直接绑定时，`Positions.followed` 允许多次引用 `y`。两种写法都把子结果放在 `O.saved 0`，后续绑定依次占用新位置。`O.arg` 仍指向当前调用者的字段。
- [结果族只取首指标](../../spec/conformance/cases/static/accept/recursive-return-short-prefix.sp)时，`C(n)` 的元素仍可用于 `W(n, p, y)`。每次都取对应族声明的前缀，[把 `p` 换成新字段](../../spec/conformance/cases/static/reject/recursive-return-stale-prefix.sp)会使这个证据失效。更换隐式族时，[新指标与原来的字段](../../spec/conformance/cases/static/accept/recursive-return-pullback.sp)还可能来自不同的调用。

`Run.fold` 沿同一条调用链传入实参，再按相反顺序接回各层计算。选择任意一次访问，`ContextAt.body-typed` 在只多出一个子结果变量的环境中证明整个外层表达式的类型。`insert` 允许填入任意符合该次子目标的源码项，`recovers` 证明填入实际剩余计算得到的正是整份展开式。即使多次访问同一行，`AtStep` 也按访问次序区分它们。`at-motive` 把子目标的全部指标实例化，`at-child` 证明余下源码具有该类型，`from-here` 和 `same-source` 在接回外层计算后恢复初始赋型和结果。`body-preserves` 直接解释开放表达式的赋型推导，`body-computes` 证明带入任意子结果后求值与逐层接回相等。`resume-substitution` 证明代入与接回的次序可以交换。只有此前全是尾调用时，`same-motive` 才直接给出两端目标相等。

检查器还记录了每次实际推得的类型，含无类型标注的初始值。`post-at` 用从零开始的行号和嵌套实参路径定位首次失败，`Suffix.through-error` 核对截至该处的推导。[未被使用的错误绑定](../../spec/conformance/cases/static/reject/recursive-return-unused.sp)、[内层实参](../../spec/conformance/cases/static/reject/recursive-return-inner-domain.sp)和[内联子调用](../../spec/conformance/cases/static/reject/recursive-return-inline-domain.sp)都必须在对应的位置停止。

[OperandFlow](../Inference/Program/OperandFlow.agda) 将闭包中每次调用的位置和捕获来源逐项与终止检查器核对，再交给与普通回调共用的环检查。直接传入 `B` 没有捕获调用，写成 `i => B(i)` 则有一次。计算得到的字段和新建函数不能冒充原参数。保存的 `seed` 也不能充当新绑定的 `i` 的下降证据。

在[带嵌套守卫的三字段调用](../../spec/conformance/cases/static/accept/recursive-dependent-guarded-reindex.sp)中，只有 `p` 出现在返回类型里。外层守卫失败时，递归分支保留 `p, q`，更换 `E`，传入 `carry(i, p, q, r)`，并改写回调。两个守卫都成功时，另一个递归分支保留所有族，更换 `q, r`。从同一次选择得到的 `Given.output-index` 和 `Given.actual` 分别核对跨模块展开后的指标和最终完整应用，因而能发现结果类型没有提到的字段被换错。

[ProgramMotive.Recursive](ProgramMotive.agda) 把每次访问的整组字段和操作沿指标等式搬运。`Kernel` 在小类型片段分别构造源码的赋型项 `source-typed`、执行结果的赋型项 `typed` 和连接两者的 `Id` 证明。`After` 对任意内核代入解释这三个项。这里的 `Id` 不提供任意 Spore 表达式的定义相等判定。当前证明要求每个字段族取首指标与所有前序字段，结果族可取一段前缀。递归时各族可以重新计算各自的参数，首指标统一沿用新指标或固定在调用者的指标上。字段表达式由变量与已声明的纯函数应用组成。这条调用链记录每个被选中的分支如何继续一个子调用。下节把同一套规则用于一棵调用树。

[守卫与非尾递归混合](../../spec/conformance/cases/static/accept/recursive-return-guarded.sp)时，给定 `[0, 1, 2]` 和种子 `-4`，先走守卫成功的第 2 臂，随后两次走第 3 臂，最后走空列表分支。每次调用的种子依次为 `-4, 0, 1, 2`。检查器保留已检查的绑定、匹配和守卫，把分支编号与原调用一起取出。用该调用的隐式和显式实参实例化声明的返回类型，再单独归约这次调用。即使外层丢弃子结果，也能逐层核对。

`Sample.visits` 从同一份 `CallTrace.Chain` 核对每次访问的位置和数据实参，`Sample.children` 核对子结果的指标和表达式，`Sample.actual` 则核对原始定义归约得到的最终表达式。`child-at` 证明第 `j` 条子结果恰好来自深度 `j + 1` 的 `ContextAt`，即使多次走同一分支也是如此。样本只用于对照实现，开放证明不以样本深度为限。

#### 一个分支中的多次递归和结果匹配

[二叉树](../../spec/conformance/cases/static/accept/recursive-result-binary-tree.sp)的分叉字段是 `next : Bool -> Tree`。一个分支分别递归到 `next(true)` 和 `next(false)`，再对两个 `Option[C(n)]` 依次做匹配。设取出的值为 `x`、`y`。分支先用 `x` 算出 `b`，再用 `y` 得到 `proof : D(n, b, y)`。因此可以写 `join(n, b, y, proof)`，但[用另一侧的值构造证据](../../spec/conformance/cases/static/reject/recursive-result-other-child.sp)会留下不同的指标。

这里有三项需要分别核对。

1. **每次调用是否成立。** [Branch](../Inference/Program/Branch.agda) 以出现位置区分请求。[Iteration.Branches](../Inference/Program/Iteration.agda) 对每个位置检查数据实参、指标变化、字段和回调，并从同一份良基证明构造 [CallTrace.Tree](../Inference/Program/CallTrace.agda)。[一个子调用下降，另一个把原列表传回](../../spec/conformance/cases/static/reject/recursive-siblings-no-descent.sp)时，后者使记录的调用关系不良基。这个结论只针对该关系。单次递归可以通过 [BranchLinear](../Inference/Program/BranchLinear.agda) 嵌入，`resumes` 证明它接回相同的计算。
2. **证据属于哪个值。** [BranchCheck](../Inference/Program/BranchCheck.agda) 记录每个值的族和指标，允许同一操作多次取同一个族的参数。[再次匹配同一次调用](../../spec/conformance/cases/static/accept/recursive-result-reopen.sp)时，两个名字可以指向同一个载荷。[两个调用的实参逐项相同](../../spec/conformance/cases/static/accept/recursive-result-same-application.sp)时，[BranchSharing](../Inference/Program/BranchSharing.agda) 也允许复用载荷，但保留实际匹配的是哪一个结果。[只换回调](../../spec/conformance/cases/static/reject/recursive-result-changed-callback.sp)就不能再据此转换。[让匹配产生一个局部定义](../../spec/conformance/cases/static/accept/recursive-result-dependent-join.sp)时，两个分支必须给出相容的类型，写出的指标和展开后的指标都不得[带出本臂才有的名字](../../spec/conformance/cases/static/reject/recursive-result-escaping-index.sp)。
3. **实际执行了什么。** 静态检查包括[不会选中的行](../../spec/conformance/cases/static/reject/recursive-result-unselected-call.sp)。[BranchRun](../Inference/Program/BranchRun.agda) 只记录选中路径上的进入、子结果、匹配对象与行号、匹配绑定值。[BranchInvocation](../Inference/Program/BranchInvocation.agda) 的 `Applied.derivation` 在开放字段上产生赋型推导。`With.from-source` 实例化推导，`preserves` 从执行树赋型，`computes` 识别两条路径的结果。`Under.agrees` 同时替换数据、字段与回调，比较完整记录。[ProgramTree](ProgramTree.agda) 沿原调用者的指标等式进入与单次递归共用的内核解释。

#### 直接从原文复核

[SourceCertificate](../Inference/Program/SourceCertificate.agda) 的 `check text n` 只接收文件原文和局部转换搜索额度。[BranchSource](../Inference/Program/BranchSource.agda) 从字符读到文件末尾，解析声明、模式、实参和返回块，按词法作用域确定出现位置。检查器独立尝试第一项数据严格下降的矩阵。成功时 `Proven.execute` 给出每组相关输入的执行树，输入大小和递归深度不受 `n` 限制。对于另一份产生相同声明执行树的证明，`Compared` 逐输入证明指标、答案和事件相同。调用者可用实现导出的矩阵重新证明终止，再做这项比较。

原文入口覆盖带显式族和回调参数的单声明折叠。数据为整数列表或上例的二叉树，允许一个布尔守卫参数。结果可直接属于某个族，也可使用 `Option` 或所支持的自定义空构造子与单载荷构造子。[跨指标的两个调用](../../spec/conformance/cases/static/accept/recursive-result-mixed-indices.sp)可以各自改写族、字段和回调。后一个递归请求的输入仍来自原调用者和数据模式，不能依赖前一次递归算出的值。这里也没有覆盖任意归纳族、互递归、一般终止度量或运行时箭头。

未读懂、搜索额度不足、不能证明下降时都不签发证明。只有从具体失败位置构造出的 `¬ Blocks.Typed` 才反驳这个片段的局部赋型。原文读取器与 Rust 前端各自接受的完整文件集合是否一致，以及编译、链接和真实运行时行为，仍需另证。

#### 逐点结论与开放转换

[递归建立的不变量](../../spec/conformance/cases/static/accept/recursive-id-invariant.sp)可供另一个查询复用。`Family.Via` 要求两份程序的定义、调用矩阵和两个端点逐项一致，还要证明新见证满足共同端点。即便如此，[直接写 `refl(seed)`](../../spec/conformance/cases/static/reject/recursive-id-blocked-refl.sp) 仍可能因开放转换停住而失败。

下面两份源码都把应传的第二项 `y` 写成第一项 `v`，都在相同位置被拒绝。它们说明为什么需要区分开放转换、逐点结果和具体反例。

| 外层守卫 | 分支运行时能推出什么 | 机械核对 |
| --- | --- | --- |
| [`even(rest)`](../../spec/conformance/cases/static/reject/recursive-dependent-guard-locally-blocked.sp) | 内层模式又取出一项，故偶数长度的 `rest` 至少有两项。剩余列表非空，下一次调用覆盖种子。 | 每个具体输入的结果正确，但检查 `p` 时没有所需的开放等式。 |
| [`even(xs)`](../../spec/conformance/cases/static/reject/recursive-dependent-guard-wrong-result.sp) | 两项就能进入该分支，剩余列表可以为空。 | 对 `[0, 1]`，声明算出 `1`，错误分支算出 `0`。Agda 用检查器的同一组实参构造反证。 |

#### 两边都停在模式测试上时怎样判断转换

[只取单元素列表的值](../../spec/conformance/cases/static/accept/match-suspended-fallback.sp)的 `single(xs)` 在列表长度未知时停在第一个模式上。在证明的回退臂，`refl(single(xs))` 仍然成立，因为两端和见证停在同一处。若[把见证改用另一个列表](../../spec/conformance/cases/static/reject/match-suspended-fallback-other.sp)，三个表达式都会停下来，但它们等待的输入不同。例如取 `xs = []` 和 `ys = [1]`，两端返回 `9`，见证返回 `1`。

[Conversion.meeting 和 via](../Inference/Program/Conversion.agda) 证明，两个机器状态的调用在既有定义转换关系下可转换，当且仅当它们有到达同一状态的有限归约。证明对转换推导做归纳。若中间经过刚性树，沿转换传递读回结果并用读回的单射性恢复相同值。若一直是调用，[Machine.forks](../Inference/Program/Machine.agda) 用单步的确定性接合任意两个前缀。两个方向都不要求先有终止证书。

[Execution.Stopped](../Inference/Program/Execution.agda) 判定固定机器上两个已停状态能否汇合。[StateEquality](../Inference/Program/StateEquality.agda) 比较整个状态，包括未试的分支、环境和后续调用。若两边都不能再走一步，共同后继只能是这两个状态自身。

源码比较还可以在暂停的匹配内部展开定义。[Congruence](../Inference/Program/Congruence.agda) 逐行对齐模式、守卫和结果。在新绑定下证明[返回 `keep(y)` 和返回对应的 `next`](../../spec/conformance/cases/static/accept/match-congruent-guard-binders.sp)一致。若[改动后续守卫](../../spec/conformance/cases/static/reject/match-congruent-guard-changed.sp)或[改动回退臂](../../spec/conformance/cases/static/reject/match-congruent-pending-fallback.sp)，同一主语不足以保证结果一致。

把 [`rotate(xs, a, b)`](../../spec/conformance/cases/static/accept/conversion-recursive-binders.sp) 展开两次，守卫分别从 `wrap` 产生的单元素列表绑定 `first` 和 `second`，随后应调用 `rotate(tail, first, second)`。若[把第一个参数也换成 `second`](../../spec/conformance/cases/static/reject/conversion-captured-recursive-argument.sp)，输入 `[1, 2]` 会把结果从 `1` 改成 `2`。`Congruence.fresh` 给两侧绑定同一组新位置，并把旧环境一起移开。这样，只要后续比较成功，结论就适用于能通过该模式的任意赋值。

开放比较可能用完额度。[交换两个递归参数的位置](../../spec/conformance/cases/static/accept/recursive-id-reordered-inputs.sp)后，比较 `keep(xs, seed)` 和 `hold(seed, xs)` 时，每层都先把空列表臂的 `identify(seed)` 和 `seed` 对齐，再进入非空臂，在新尾部遇到原问题。到最后一层时，比较空列表臂本身已经没有剩余额度。`Probe.verdicts` 逐层核对两个余额和对应的结果分支。`cutoff-at` 只说明这次搜索停了。源码中的 `invariant` 另由递降和两个分支的推导证明。

[嵌套条件](../../spec/conformance/cases/static/accept/match-nested-stopped-condition.sp)中，内层测试可能尚在等待 `swap(b)`。[Continuation.Pending](../Inference/Program/Continuation.agda) 在等待处拆出后续计算。[Suspension](../Inference/Program/Suspension.agda) 对两边相同或已证明相容的计算共用一个新槽位，再比较剩余部分。实际代入后，终止证明提供这个槽位的值，`Pending.supply` 把原来的执行接回去。这个步骤解释了经过细化的判断，原始机器的停点判据保持不变。

`local-context` 对两条归约前缀做同一次代入，再接上任意相同的求值栈。即使代入解除了停滞，两端仍可转换。[Substitution.plug](../Inference/Program/Substitution.agda) 只替换旧栈帧中的值。新栈帧可以含有原代入无法产生的变量。例如输入为 `[11, 22]`、`true`、`99` 时，把上面的 `select`、`nested` 和局部见证 `y` 的结果分别与新变量 `z` 配对，三者都得到 `(22, z)`。对新栈帧再做一次旧代入，可能错误地替换掉 `z`。

反过来，代入后的结果未必是原程序的结果。[Substitution.split](../Inference/Program/Substitution.agda) 沿一条已停下的执行轨迹，恢复原程序唯一的停点。前半段是原执行加上代入和新栈，后半段从停点继续，可以进入刚被解开的守卫，也可以把值交给新栈。[Execution.Goal.settle](../Inference/Program/Execution.agda) 只需见证一侧的轨迹，即可把同一个最终状态传给两端，即使它仍停在守卫上。若原程序到不了任何停点，代入、加栈和转换都保持这一性质。搜索用完步数不能证明这件事。

新栈为空时得到 `local-commutes`。对确实进入分支体的执行，[Arms.Sound.branch-body](../Inference/Program/Arms.agda) 在选取后续代入之前就给出共同结果，代入后的三个计算都能把相应的结果交给调用者。若两次代入产生的局部环境在该叶子的类型上下文中相关，`local-related` 用 [Fundamental.Total.evaluate](../Inference/Program/Fundamental.agda) 构造两次见证求值。沿共同后继继续执行，得到每次代入后三个表达式的相同结果，还得到两次结果之间的高阶关系。

#### 守卫相同，后续调用不同

`pick(xs, enabled)` 在列表非空且开关开启时取首项，其他时候返回 `0`。在非空列表的证明分支，两端都是 `mark(pick(xs, enabled))`。当开关未知时，先停在 `pick` 的守卫，栈上还有一次 `mark` 调用。三份源码的四个具体探针全部通过。

| 源码 | 开关未知时检查见证 | 开关确定后 |
| --- | --- | --- |
| [保留调用](../../spec/conformance/cases/static/accept/match-guard-continuation.sp) | 见证也等待执行 `mark`，两个转换都成立 | 列表为 `[7]` 时，开启得 `7`，关闭得 `0` |
| [省去恒等调用](../../spec/conformance/cases/static/reject/match-guard-continuation-open.sp) | 见证没有等待执行的 `mark`，两个转换都被反驳 | `mark` 单独测试 `7` 并返回 `7`，其余输入原样返回。所有具体实例都成立 |
| [省去会改变结果的调用](../../spec/conformance/cases/static/reject/match-guard-continuation-changed.sp) | 首次失败位置与上一行相同 | `mark` 把 `7` 改成 `8`。取 `[7]` 并打开开关，两端得 `8`，见证得 `7` |

第二行由 `Cases.verify` 证明所有暴露分支的实例，并由 `Open.stuck` 反驳开放转换。第三行给出有类型的具体反例。两种拒绝可以出现在同一位置，原因需要分别证明。

#### 守卫和调用之间的中间状态

[Progress](../Inference/Program/Progress.agda) 把 [Fundamental.Total.preserve](../Inference/Program/Fundamental.agda) 的结果关系保留到求值的任意位置。机器状态包含尚未完成的调用、参数、局部绑定和回退分支。此处的类型是整段计算的结果类型。求值栈顶可能正在算一个布尔条件，整段计算仍然返回函数。`Opening.ReviewAt.Evidence.AtPair` 对同一位置的两次相关代入使用这个关系，分别用两次转换得到左右端点和见证的六条执行。

给定可以完成的严格求值，`Client.cut` 构造出唯一的客户端停点。它或者已经返回，或者恰好请求了一个不可见定义。后者保留原来的调用、实参和栈。继续代入并追加任意调用者，原前缀和剩余求值仍能接在一起，原来的权限拒绝仍然成立。`Extend.coherent` 证明，若扩大可展开的范围，从这个停点继续与从头计算会到达同一状态。`Extend.required` 证明，即使中途代入新参数并追加任意调用者，能完成的更大权限也必须允许此前被拒绝的这次请求。定理可反复应用，不限制嵌套的守卫和递归次数。

[Computed.unchanged](../Inference/Program/Facts.agda) 证明后续计算在选择分支时，已经能求出的主语不会被局部方程覆盖。若主语仍卡住，可以查找当前作用域里关于同一计算的方程。例如[守卫测试 `alias(xs)`](../../spec/conformance/cases/static/accept/match-guard-computed-condition.sp) 成功后，`number(any(xs))` 可以选中真分支。即使 [`any` 的定义体不可见](../../spec/conformance/cases/static/accept/match-guard-hidden-condition.sp)，也可以使用实测结果。若[改测 `alias(ys)`](../../spec/conformance/cases/static/reject/match-guard-other-condition-input.sp)，取 `xs = []`、`ys = [1]`，目标指标为 `0`，回调收到 `1`。

检查返回类型时还有一步。[Premise.justify](../Inference/Program/Facts.agda) 从主语的求值、先前失败的测试和当前成功的模式得到局部等式。它可以直接用于比较指标。这个等式不会替后续调用选择分支。举例来说，`index(0)` 算得 `0`，源码仍需检查 `1 => k(1)`。

| 源码 | 局部判断 | 实际执行 |
| --- | --- | --- |
| [目标为 `C(keep(index(0)))`](../../spec/conformance/cases/static/accept/conversion-tested-constant-alias.sp) | `keep` 透明，比较指标时可用 `index(0) = 1` | 只能进入兜底分支，返回 `k(0)` |
| [把回调实参改成 `2`](../../spec/conformance/cases/static/reject/conversion-unrelated-impossible-index.sp) | 模式没有给出 `index(0) = 2`，拒绝 | 该分支不可达 |
| [让 `shift` 再检查这个值](../../spec/conformance/cases/static/reject/conversion-known-condition-consumer.sp) | `shift(index(0))` 实际算得 `5`，不能用假设算成 `3` | 兜底分支仍正确 |
| [兜底分支也返回 `k(1)`](../../spec/conformance/cases/static/reject/conversion-impossible-index-fallback.sp) | 第二个分支没有第一个分支的等式 | 目标为 `0`，回调收到 `1`，得到反例 |

[嵌套守卫](../../spec/conformance/cases/static/accept/match-impossible-guard-assumption.sp)和[布尔条件的反面](../../spec/conformance/cases/static/accept/conversion-known-else-index.sp)复用同一个证明。仅知道某个整数不等于 `1`，一般不能在开放环境中把它替换成 `0`。[这个定义](../../spec/conformance/cases/static/reject/conversion-unresolved-residual-index.sp)的确只返回这两个数，所有实例都正确，局部转换仍然失败。

#### 跨模块展开哪些定义

[Transparency.Client](../Inference/Program/Transparency.agda) 按 [S-visibility](../../spec/semantics.md#s-visibility) 固定调用者模块。每次调用只允许展开同模块或标记 `open` 的定义。`Replace` 证明同时替换所有不可见的定义体后，可见归约前缀和转换在两个方向都保留。相同的私有调用可以相互比较，[不能直接把它当成其返回值](../../spec/conformance/cases/static/reject/conversion-private-call-result.sp)。

[Requests](../Inference/Program/Requests.agda) 按头部求值顺序逐次请求定义体。[直接调用 `forget(sealed(b))`](../../spec/conformance/cases/static/accept/conversion-unused-private-call.sp) 时，`forget` 返回常量，不需要请求 `sealed`。[先用模式绑定结果](../../spec/conformance/cases/static/accept/match-bound-private-call.sp) 时，先记录一次拒绝，仍可继续展开 `forget`。[先保存再传给恒等函数](../../spec/conformance/cases/static/accept/conversion-same-private-call.sp) 时，同一个私有应用会再次被请求。

[HeadSyntax](../Inference/Program/HeadSyntax.agda) 固定请求、实参和暂停项的表示，不用读取任何定义体。[ClientHead](../Inference/Program/ClientHead.agda) 把一次头部观察写成[请求序列](../Inference/Program/Script.agda)。遇到不公开的定义后，外层仍能选择分支、忽略结果或再次请求。只要两套权限在这次实际访问的每个位置给出相同答复，`Recorded.replay` 就能用任意更大额度重现整份记录和结果。反过来，在同一组真实定义上，即使只要求访问记录相同，`necessary-answers` 也能还原所需答复。这包括第一次拒绝以后的访问。

以 `Parcel.Many` 的 `ready` 字段为例。它的值是一次客户端不可展开的 `flag(true)`。

| 写法 | 头部观察 |
| --- | --- |
| [省略字段](../../spec/conformance/cases/static/accept/match-omitted-private-field.sp) | 不请求 `flag`，读取列表首项。 |
| [写成 `ready: _`](../../spec/conformance/cases/static/accept/match-wildcard-private-field.sp) | 请求被拒绝，通配模式仍然成功，读取列表首项。 |
| [测试 `Bool.True {}`](../../spec/conformance/cases/static/accept/match-private-field-reordered.sp) | 整个匹配等待结果，不能[擅自选择第一臂](../../spec/conformance/cases/static/reject/match-private-field-assumed.sp)。 |
| [公开 `flag`](../../spec/conformance/cases/static/accept/match-open-field-reordered.sp) | 测试得到真，第一臂返回首项。 |

[ClientSound.observes](../Inference/Program/ClientSound.agda) 证明观察结果与完整执行的联系。若原表达式在代入后严格求值得到 `v`，原来的完整观察便给出 `Saved`。它保存与 `v` 对应的头部或延迟计算、原始环境和调用参数。比如 [`captured(x)(y)(x)`](../../spec/conformance/cases/static/accept/conversion-hidden-returned-function.sp) 在私有函数处暂停，三个实参都要留下。对数据值，`reads` 给出代入后完整读取 `v` 的推导，`agrees` 保证再次读取结果唯一。这个定理只需要代入后的执行。原开放项可以停在守卫上。

`Client.observes-run` 把观测关联到 [Simulation](../Inference/Program/Simulation.agda) 从完整执行导出的按需推导。每个定义体请求和每次选臂都占一个位置。守卫失败前的展开保留在记录中，失败的臂本身没有选中。直到第一次拒绝，两边的顺序相同。发生拒绝后，`Hidden.preserves` 保证客户端整份记录仍不受私有定义体变化影响。

`Client.Completed` 从任意完成的按需推导计算足够的回放深度。到达这个深度后，客户端能重现完整顺序，当且仅当这次执行实际请求的每个定义都可见。比如 `forget(sealed(b))` 只需看见 `forget` 和外层包装函数。先匹配再传参时，两个程序都能返回 `7`，请求序列却不同。这个界限用于证明回放。实际检查器仍有自己的步数限制。

[Progress](../Inference/Program/Progress.agda) 和这里的按需推导使用同一条完整执行。两者要求的展开权限可以不同。严格求值 `forget(sealed(b))` 时，要先计算实参，因而会停在 `sealed`。检查器只求头部，可以直接得到 `7`。不能把严格求值的停点当作检查器发出的请求。

[Arms.For.Client.Probe.AtInput](../Inference/Program/Arms.agda) 用同一个有类型的赋值生成两个端点和见证的执行。每个位置的 `Explanation` 都带着本次执行的请求证明。`Written.Terms` 把同一份开放观察交给任意一对相关调用者。每个表达式分别得到两个结果及相应的逻辑关系。即使某个转换失败，这六次解释仍然有效。

`Written` 接收检查器导出的 `accessOpen`。这条等式把三个开放项的请求记录和头部与 Agda 的求值结果逐项对齐。[`Observation`](../Inference/Program/Arms.agda) 的类型同时固定声明组、问题、分支树和访问权限。即使两个查询最后都返回同一个整数，也不能把用左端点代替右端点的查询记录交给原来的 `Id`。

在 `Chosen.AccessLog` 中，`replay` 证明只要每次查找都给出原来的回答，包括原先被拒绝的请求，任何不小于原额度的求值都会重现三个完整回答，连同暂停的实参和环境。`logs` 只取其中的事件序列。反过来，两套权限若都从同一张声明表取定义，`requires` 从相同的事件序列就能推出相同的查找回答，无需预设结果一致。例如[重复守卫](../../spec/conformance/cases/static/accept/match-private-repeated-guard.sp)允许展开 `test`，在私有的 `any` 处记下一次拒绝。授予 `any` 的展开权限后，再大的额度也无法重现这条拒绝记录。换过定义体的两张声明表不能用这个反推。

每个 `Chosen.Replies` 使用[调用证明](../Inference/Program/Delivery.agda)的 `Invocation.runs`。同一次调用的赋型和执行确定实参，再把原来的三个开放回答解释到这些实参上。对于有数据布局的结果，`left-read`、`right-read` 和 `written-read` 分别证明求出左端、右端和见证的完整值，三者都等于起始内核应用的指标。这里复用同一份开放记录，递归深度不受观察额度限制。

`Written.Converted` 用通过的转换证明，在每个调用者处同时给出两个端点和见证的公共值。[Relation.converse](../Inference/Program/Relation.agda) 在函数和树的选择器上交换实参，再交换实际执行。`reverse-inputs` 只反转自由参数上的关系，递降证据由各自的执行重新建立。两个公共值仍然相关，数据类型上还可以证明它们相等。这不要求两个回调的语法相同。

#### 换掉实现后还能用原来的证明吗

[原来的 `via(x)`](../../spec/conformance/cases/static/accept/conversion-nullary-opaque.sp) 和 `via(y)` 都调用私有的 `hidden()`。客户端读到了 `via` 的定义体，在 `hidden` 处得到拒绝，没读过 `select`。[换一个实现](../../spec/conformance/cases/static/accept/conversion-replaced-private-body.sp)，让 `hidden()` 改用递归版 `select([1])`。完整执行的值从 `11` 变成 `17`，每个程序内部的等式仍然成立。

[Written.reuse](../Inference/Program/Arms.agda) 固定投影的名字位置和查询。比较两端和见证时保留暂停的实参和环境，并沿保存的环境消去变量别名。原来的三个开放结果要在这一步之后相同。新程序须独立通过赋型和递降检查。只要按同一规则比较时仍能取得原来的三份结果，`after-input` 就能在新实现的三次执行中分别解释它们。[same-value](../Inference/Program/ClientSound.agda) 对同一赋值证明三个值相同。这里无需假定新实现的转换成立。

- 未改变已查找的定义时，[Script.answers](../Inference/Program/Script.agda) 逐条比较查找结果。可见时要求定义体相同，被拒绝时只需仍然拒绝。`Written.transfer` 据此重放原有求值，给 `reuse` 提供证据。
- [再改写公开的 `via`](../../spec/conformance/cases/static/accept/conversion-replaced-public-body.sp)，先匹配 `select([])`，再调用 `hidden()`。多了一次定义查找和分支选择，原来的查找条件已不满足。新程序的 `accessOpen` 核对通过后，`recorded` 仍能提供相同的完整结果。`Retains` 允许三条访问记录分别变化。

[把 `hidden(n)` 的结果保存后再用](../../spec/conformance/cases/static/accept/conversion-same-private-call.sp)，与直接调用 `hidden(n)` 相等。[交换保存与直接调用的位置](../../spec/conformance/cases/static/accept/conversion-replaced-saved-call.sp)，同时让私有函数返回 17，查找和原始实参都变了。[Aliases](../Inference/Program/HeadSyntax.agda) 在每个保存的环境里追踪变量，递归处理记录字段、变体和闭包。暂停的非变量表达式仍保留代码和环境。证明用严格机器实际选中的绑定说明，消去别名对任意后续赋值都保义。

若[只把原程序中保存的实参改为 0](../../spec/conformance/cases/static/reject/conversion-replaced-private-argument.sp)，访问记录和打印的头部逐项不变。取 `n = 2` 时两端分别得到 0 和 2。假如任何额度能在消去别名后保留原有的结果，`reuse` 就会给出与这个反例冲突的等式。

只看打印的头部会丢掉重要信息。[`captured(x)(y)` 返回 `x`](../../spec/conformance/cases/static/reject/conversion-hidden-argument-erasure.sp) 时，和 `captured(x)(0)` 逐点相等。若[改为返回 `y`](../../spec/conformance/cases/static/reject/conversion-replaced-hidden-argument.sp)，取 `y = 8` 就能区分两边。两份源码的请求记录、函数位置和实参数量一致，客户端都拒绝 `refl`。后一份的反例经同一个 `transfer` 反证前一份没有共享的完整结果。这个条件足以搬运证明，逐点相等并不蕴含它。

#### 同一个泛型定义在多处展开

在[泛型递归守卫](../../spec/conformance/cases/static/accept/match-generic-recursive-guard.sp)中，`latest[A]` 取列表最后一个元素，空列表返回种子。先计算 `latest([true], false)` 来选择分支，再计算 `latest[Int]([x], 0)` 得到 `x`。两次调用分别在 `Bool` 和 `Int` 上递归。[把开关改为 false](../../spec/conformance/cases/static/reject/match-generic-recursive-fallback.sp) 会返回 `0`，取 `x = 1` 即可反驳等式。

[Replay.Instances](../Inference/Program/Replay.agda) 为同一声明保留一份以类型和调用目标为参数的定义体。`Body` 核对正在安装的定义对应哪个声明和哪些类型实参。`Link` 要求每个调用目标的两个索引都相同。例如 [`box[B]`](../../spec/conformance/cases/static/accept/conversion-generic-list-argument.sp) 中的 `keep[List[B]]` 在 `B = Bool` 时只能链接到 `keep[List[Bool]]`。即便[类型实参不影响结果](../../spec/conformance/cases/static/accept/conversion-generic-unused-parameter.sp)，也不能对换。递归调用矩阵取自原声明，实例化后仍须重新证明赋型和良基性。

这里处理的是检查器为纯辅助函数实际求出的有限组闭合实例，类型参数形如 `[A: Type@<0>]`。省略的实参取自已检查的应用。显式书写的实参及声明中的绑定先同内核项核对，再由 Agda 做类型代入。Rust 负责恢复隐式解和投影名义类型。此处没有对所有类型参数证明一般多态性，也没有处理要求无限多个不同实例的递归。

#### 从程序字段到内核项

[ProgramData](ProgramData.agda) 为整数、布尔、单位、列表、和与积给出内核类型，证明读回忠实。[ProgramKernel](ProgramKernel.agda) 在整数槽位上将开放数据直接写成内核项。[ProgramFields.Identify](ProgramFields.agda) 沿用 [ExpressionModel](ExpressionModel.agda) 的逻辑字段接口。它分别求值左端点、右端点与见证，用两次转换把见证上的自反证明搬到两个独立字段之间的内核 `Id`。整棵树、单独暴露的分支和每个末端应用位置都用这个构造。

`ProgramFields.Whole` 接受在任意输入下成立的三次执行证明。它既能接收 [ProgramMotive](ProgramMotive.agda) 的有序程序和递归归纳结论，也能接收 `Written.reuse` 和 `Written.transfer` 的结果。换掉 `hidden` 后，端点和见证按新实现分别求值，再构造新程序的内核 `Id`。这个步骤没有假定两个程序之间存在 `11 ~= 17`，也没有把逐点相等当作开放转换。

- `Ordered.proof` 接收原调用者，按源码顺序求值。单独暴露一个分支时，`AtArm.proof` 仍用同一个调用者。
- `AtSite.proof` 在该位置的局部赋值上构造 `Id`。`Caller.reconstruct` 从保留的参数读回内核调用者。端点使用这个调用者，见证可以使用局部绑定。`local-related` 提供三次求值的一致性。
- 任意内核代入后，`Natural.commutes` 把三个字段值分别对应回源码运行。`AtSite.agrees-with` 证明局部见证的值与同一调用者上的整棵树及每个暴露分支都一致。这不要求被遮住的分支在运行时可达。

`Selected.applies` 排除停在中间递归调用的情形。`Selected.written` 证明实际选中的操作数来自原源码。`Selected.same-index` 把该位置的值与有序计算的值对应起来。`Application` 可以在更大的上下文中接收任意层级的依赖族和回调。沿 `Id` 搬运后，`After.from-site` 证明再作任意内核代入，回调作用于该位置的值，得到的结果与整棵树的解释一致。证明无需反推回调的参数。

`WithFields` 要求内核字段数与源码中转交的字段数一致。[Kernel.Pattern.Literal](../Kernel/Pattern.agda) 把已赋型的分量依次应用到同一个回调上。每个分量可以依赖指标和所有较早分量。`Supply.After.from-site` 和 `computes` 在任意进一步代入下，把真实末端调用对应到搬运后应用这些分量所得的内核项。

也可以先把后续参数留作变量。在 [`deliver`](../../spec/conformance/cases/static/accept/recursive-dependent-open-helper.sp) 中，令 `i = values.latest(xs, seed)`。先引入 `p : B(i)`，再引入依赖于它的 `q : D(i, p)`，得到类型为 `C(i, p, q)` 的内核项 `Bind.body`。检查这个项时不需要先找到参数类型的闭合值。取 `B(i) = (i ~= 1)` 和 `D(i, p) = (p ~= p)`。若列表为 `[5, 7, 2]`，`i` 算出 2，因而没有能提供 `p` 的闭合代入。

[Kernel.Arguments](../Kernel/Arguments.agda) 按字段表归纳，允许空表、类型参数和依赖于先前参数的证明。`ambient` 去掉新绑定，`lift-fields` 把原代入逐次提升到各字段。`commutes` 证明两种投影在共同前缀上一致。反过来，`joint` 从任意一对相容的赋值构造同时实现两者的环境。`Bind.Compatible` 在这个环境中解释开放项，不要求每个语义值都有对应的源码字面量。

`Bind.After.from-site` 把任意后续代入下的开放项接到实际选中的末端调用。有了实参推导，就能构造内核代入 `Supply.substitution`。[模式消去](ProgramGoal.agda) 和这里的 `unpack` 共用 `Pair`。拆出第一项后，下一项的类型已经代入这一项。`Supply.After.same-result` 证明在任意后续代入下，两种计算方式给出相同的结果。一种把这份代入应用到 `Bind.body`，另一种逐项应用回调。比较时先沿 `fields-agree` 搬运结果，保留返回类型对全部参数的依赖。

局部赋值由槽位映射、赋值后的环境赋型和这个位置实际使用的等式组成。对于闭合数据，`AtSite.sample`、调用者样本和反例搜索共用 [Family.data-env](../Inference/Program/Family.agda)。它逐项检查类型和已组装分量的来源，不能凭空给某个分量增加递降事实。环境含高阶值时，`AtSite.instantiate` 直接接收 `Envs` 证据。

回放另用 `Examples.evidence` 检查每个位置。[Family.suggest](../Inference/Program/Family.agda) 给局部变量和所用的结果槽位提出代表值，`Local.candidate` 再检查环境与等式。如果所用的等式含有可判定的矛盾，`Facts.Compare.inconsistent` 必须从客户端能执行的一条归约证明所有代入都无法满足它。`Local.unselected` 进而排除任何实际选择该位置的执行。`Examples.instances` 给出局部赋值是否存在的判定，`Examples.reached` 为每个真正选中的位置给出实例。找不到样本也证不出矛盾时，回放失败。通用的 `AtSite` 构造不依赖样本。

例如在[带守卫的回调](../../spec/conformance/cases/static/accept/recursive-guard-motive.sp)中，给列表 `[11, 22]`、开关 `true` 和默认值 `99`。守卫绑定 `y = 22`，外层模式绑定 `x = 11` 和 `tail = [22]`。恢复调用者时依次去掉 `y`、`x` 和 `tail`，见证仍能取到 `y`。两端独立计算也得到 `22`。

**适用范围。** 该程序片段支持已解析的纯函数、顺序守卫、嵌套模式、有限和与积、列表、特定良基树以及高阶参数和结果。定义的显式参数组可以为空。投影中的坏环不能单独证明源码发散。程序回放识别数据上的 `Id` 和 `C(i, p₀, …)`，允许在末端递归调用同一声明。后续参数必须保持原有顺序和绑定，不能在递归过程中重新构造。守卫、嵌套分支与后续代入在定理中没有固定深度。搜索有步数上限，不能判定任意纯程序是否相等。解析、Rust 实现与投影的全称保义，以及运行时效果仍在此定理之外。逻辑字段解释没有把一般递归定义编译成内核原语。下节单独处理含依赖字段或多参数动机的消去。

### 依赖字段和消去动机

`C(p)` 是整个匹配的返回类型，称为消去动机。检查一条分支时，需要把原输入 `p` 换成该分支能看到的构造器。先得到哪些等式取决于模式的测试顺序。字段的类型及构造器的参数位置仍按声明顺序确定。

| 源码 | 哪个位置决定目标 | 交换或省略位置的影响 |
| --- | --- | --- |
| [三个依赖分量](../../spec/conformance/cases/static/accept/eliminate-tuple-family.sp) | 第三项的类型是 `D(x,y)`，回调结果是 `C((x,y,z))` | [两个独立分量](../../spec/conformance/cases/static/accept/eliminate-tuple-inverse.sp)可以反向传参，回调的结果类型也必须把次序换回来。 |
| [主语和多个投影](../../spec/conformance/cases/static/accept/eliminate-record-motive.sp) | `C(p, p.T, p.x, p.y)` 同时读整个输入、类型和两个值 | 即使回调仍构造原来的 `p`，单独[交换最后两个投影](../../spec/conformance/cases/static/reject/eliminate-record-motive-other.sp)也会失败。动机也可直接写成 [`p.x ~= p.y`](../../spec/conformance/cases/static/accept/eliminate-record-id.sp)。 |
| [省略字段](../../spec/conformance/cases/static/accept/eliminate-record-field.sp) | `z` 的类型仍含原来的 `B` 和 `x` | 把 `x` 换成同类型的 `y` 会失败。两个[等式证据](../../spec/conformance/cases/static/reject/eliminate-proof-other.sp)也各自保留原来的槽位。 |
| [返回类型还要匹配](../../spec/conformance/cases/static/accept/eliminate-case-projections.sp) | `Target` 取类型字段，`read` 取值字段，两次匹配的分支顺序相反 | 右支的 `value` 服从 `T`，换成 [`spare`](../../spec/conformance/cases/static/reject/eliminate-case-projections-other.sp) 会得到 `U`。 |
| [先测标签](../../spec/conformance/cases/static/accept/eliminate-tuple-tag-family.sp) | `F(b)` 随布尔标签变化，整个结果还可依赖原输入 | 对 `b` 的测试决定下一域，回调结果里还要重建标签与实际值。 |
| [标签里还有类型字段](../../spec/conformance/cases/static/accept/eliminate-case-tag-family.sp) | `From { T, sample }` 使后面的 `value` 具有类型 `T` | `take(T, sample, value)` 返回原来那一盒的 `C`。[交换后两个实参](../../spec/conformance/cases/static/reject/eliminate-case-tag-family-other.sp)能通过每次参数检查，最后重建的盒子却变了。 |
| [直接取出值](../../spec/conformance/cases/static/accept/eliminate-case-tag-value.sp) | 类型程序从 `From` 取出 `T`，取值程序返回盒子里的 `value` | `sample` 属于另一个类型字段 `U`，即便在同一个分支也[不能替代](../../spec/conformance/cases/static/reject/eliminate-case-tag-value-other.sp) `value`。 |

#### 从分支到内核项

[Kernel.Pattern](../Kernel/Pattern.agda) 用 `Fields Γ A Δ` 表示一串字段。它们可以跨层级，后面的类型可以使用前面全部变量。空串用 `Unit`，末项保留自己的类型，其余由依赖对连接。拆开主语得到 `split`，把展开的环境交还给原动机得到 `pack`。两次转换 `restore` 和 `reopen` 分别从主语和字段环境出发。`Position` 同时确定变量及经过弱化的类型。

给定任意 `C : Ty (Γ ▻ A) k` 和分支 `b : Tm Δ D`，只需内核推导 `D ≈ C [ pack ]`，`Eliminate` 就形成整个开放项。`After.branch` 允许主语还带着未归约的计算。在任意后续代入下，结果等于原分支在实际字段上的值，沿重建主语的那条等式运输到正确的纤维。这里没有假定动机为 `Id`、纤维为集合或证据唯一。`curry` 把同一正文按字段逐个抽象，`invoke-β` 在原字段环境中给出应用后的转换推导。

[Kernel.Branch](../Kernel/Branch.agda) 把待检查的后缀抽象成依赖函数，再消去头部。若引入构造器载荷的代入为 `σ`，下一域使用 `B [ σ ]`，结果同时使用提升后的 `lift σ`。`Boolean` 与 `Tagged` 共用这一规则。`Family` 和 `Condition` 用相同的开放消去项计算宇宙中的类型，再用 `El` 的合同性进行转换。[Model](../Model.agda) 解释每个新增的上下文操作和计算规则。两个独立槽位可以交换，依赖后项没有相应的无条件交换规则。

#### 从同一份源码恢复分支

以 [`C(p, p.kind, p.value)`](../../spec/conformance/cases/static/accept/eliminate-case-tag-motive.sp) 为例。匹配到 `From { T, sample }` 后，回调依次接收 `T, sample, value`。动机里的 `p.kind` 仍是整个 `From { T, sample }`，`p.value` 才是第三个实参。[空载荷](../../spec/conformance/cases/static/accept/eliminate-tuple-tag-motive.sp)则不消耗回调位置。[Shape](../Inference/Program/Shape.agda) 用同一棵构造器结构解释值和类型表达式。[Constructor](../Inference/Program/Constructor.agda) 的 `assemble` 证明代入字段与读回主语一致，`nested-at` 证明在打开载荷的上下文中解释动机与在外层记录上取投影一致。

1. [Elimination](../Inference/Program/Elimination.agda) 在已有的程序机上执行选择和守卫，停在开放回调处。它保留选中的路径、局部变量、实际算子和实参。给定将来逐个应用回调的执行，`finishes` 构造接上任意后续栈的运行，`converts` 给出相应转换。
2. [Motive](../Inference/Program/Motive.agda) 从声明及新鲜槽位依次算出字段类型。只有先前的参数可见。主语在动机中占第零位，回调自己的参数从零重新编号。`rebuild` 对整个动机做代入，包括重复出现的主语与投影。分支复用 [Telescope](../Inference/Telescope.agda) 的调用判定。[Specialization](../Inference/Specialization.agda) 证明读取前缀、实参赋型和结果转换在同时代入下保持，允许两个位置后来变成同一个值。[Instantiation](../Inference/Program/Instantiation.agda) 进一步从同一份实际参数构造程序机的代入和类型代码的代入。若字段都能读回为一阶数据，主语、字段和实参三处的读回都与代入后的代码相符。其余参数仍可含闭包。
3. [Clauses](../Inference/Program/Clauses.agda) 要求每个构造器都能选中已检查的结果，而且每个源码结果位置都被覆盖。独立检查使用 `recover` 搜索。与实现对照时，`certify` 直接组合已观察的分支推导，只再检查路径覆盖。重叠模式可能超出这一充分条件。只有确实发生了调用或结果类型不匹配时，`refute` 才能反证同一个证书。探测受阻、缺少覆盖或用尽预算均不能导出类型错误。[TypeFamily](../Inference/Program/TypeFamily.agda) 用同一判定检查类型族的定义，证明类型检查和实际计算选择了同一分支。
4. [ProgramSignature](ProgramSignature.agda) 从字段形成规则同时生成符号类型和内核类型。[ProgramElimination](ProgramElimination.agda) 将分支变为实际投影或柯里化应用。回调需要满足逐次应用的关系。结果关系可以依赖整个主语。[ProgramBranches](ProgramBranches.agda) 让两臂共享一个动机和外部参数。[ProgramResult](ProgramResult.agda) 在同一实际输入上分别执行类型和值的程序。[ProgramIndexed](ProgramIndexed.agda) 再把测试标签、特化后续参数及其回调连起来。
5. [ProgramTagged](ProgramTagged.agda) 在首字段携带依赖参数时先打开它们，再特化后续参数。`slot` 区分原来就有的字段与外部常量。增加一个字段时，只有后者的编号后移。`Successive.FromFields` 从展开环境中的正文生成两段应用，证明先传标签各字段、再传剩余字段能恢复原正文。`Cases.Project` 对直接投影分别证明类型和值的运行，无需外部回调。
6. [Observation](../Inference/Program/Observation.agda) 的 `Compare.replay` 只用源码选出的检查位置就能重建一份记录。它根据分支环境与原调用环境的长度确定局部绑定的数量，再用声明中的类型给这些绑定赋型。比较时还要交还完整的原调用环境。拒绝时只记录从第一项到首个失败处的准确前缀。

`Compare.certify` 和 `Agrees.recovered` 证明，整份记录连同原调用环境吻合，等价于逐项核对路径、主语、字段类型、局部绑定及其类型、实参和结果的检查过程、最终判定。`Compare.unique` 由此证明同一位置至多接受一份记录，包括拒绝程序的记录。它没有要求赋型证明唯一。[ProgramExamples](ProgramExamples.agda) 分别排除同型实参换序、漏采实参、遗漏或调换局部绑定。`Payload.Realize` 把结果族取为第二个投影的类型，给出两支实际返回最后一个参数的闭包和逐次应用证明。

#### 返回类型也是一次依赖调用

[ProgramGoal](ProgramGoal.agda) 的 `Form` 把返回类型所用的位置和内核中的开放族连起来。对 `C(p, p.T, p.x, p.y)`，第一个参数保留整份记录。第二个参数取得一个类型，后两个参数各自在这个类型里取值。`Read.Full` 逐步生成这些实参。对任意长度的字段组，`preserves` 证明取回的主语是原值，`agrees` 证明按声明打开的字段和逐次投影给出同一个环境。

[只取字段](../../spec/conformance/cases/static/accept/eliminate-record-values.sp)时，`C(p.T, p.x, p.y)` 的形参正好是字段上下文。用 `curry` 抽象类型代码，再用 `invoke-β` 还原它。若形参类型直接由主语决定，例如 `C(p: Box, a: p.T, b: p.T, c: p.T)`，则可[只选部分字段并重复读取](../../spec/conformance/cases/static/accept/eliminate-record-order.sp)。`Read.Append` 对每次读取单独生成位置和类型转换。`C(p, p.y, p.x, p.y)` 与 [最后改取 `p.x`](../../spec/conformance/cases/static/reject/eliminate-record-order-other.sp)有相同的域和主语，仍会得到不同的转换判定。

[重排投影](../../spec/conformance/cases/static/accept/eliminate-record-prefix.sp)时，返回族也可以只取得它需要的字段。例如 `C(p.T, p.y, p.x, p.y)` 先取得一个类型，再取得这个类型里的三个值。`Prefix` 保留按声明顺序传入的前缀。`Available` 证明下一个投影的类型在保留的上下文中已经可用。它允许跳过无关字段，也可以[回读已传入的字段](../../spec/conformance/cases/static/accept/eliminate-record-revisit.sp)。取 `p = Box { T: Bool, x: true, y: false }`，将 `C(A, a, b, c)` 定成 `a ~= c`，目标就归约到 `false ~= false`。

还需要保留代入前的形参表。例如 `C(p.T, p.y, p.T, p.x, p.y)` 给 `A` 和 `B` 都传入了 `p.T`。最后两个值可以声明成[依赖 A](../../spec/conformance/cases/static/accept/eliminate-record-prefix-repeat.sp)，也可以声明成[依赖 B](../../spec/conformance/cases/static/accept/eliminate-record-rebind.sp)。实参和最终类型都无法区分两者。`Compare.Applied` 比较源码和检查器中的原始声明，按位置取值，验证各个域在后续代入下仍一致。`Read.Prior` 从给定的类型实参往回追溯到它所绑定的形参。`Read.Declared` 要求同一份形参表的内核解释恰好给出接受这次代入的上下文。这样，任意良型的 `F` 仍能在该上下文中分别使用 `A`、`B`。

形成返回类型时复用 [Kernel.Spine](../Kernel/Spine.agda) 的应用及 β 归约。`Return.written` 保留归约前的表达式，`Return.conversion` 给出把值转回原类型后的项转换。它允许分支主体和主语中还有未归约的计算。`Presented.Verified` 用同一次机器运行分别解释转换前后的项。

[倒序调用](../../spec/conformance/cases/static/accept/eliminate-tuple-motive-inverse.sp)能区分三种顺序。字段按 `x, y` 声明，分支按 `y, x` 传参，返回类型仍为 `C(p, p.0, p.1)`。因此回调声明中的结果应写成 `C((y, x), y, x)`。如果[只改成 `C((y, x), x, y)`](../../spec/conformance/cases/static/reject/eliminate-tuple-motive-inverse-other.sp)，记录仍能还原，两个参数也都能通过检查，最后的类型转换却失败。用 `exchange` 替换动机中每一次参数引用，能同时解释主语和这两个投影。只有相互独立的域才允许在内核中这样交换。

对返回族调用，[ProgramBranches](ProgramBranches.agda) 的 `Evaluation` 在同一条记录里保存选中分支的赋型推导、实际字段、它们重建的输入和程序机运行。`Readable` 直接用记录中的字段和原调用者做后续代入，仅要求字段能读回。闭包可以留在外部参数中。

从元组字面量进入同一套消去规则时，[Kernel.Pattern](../Kernel/Pattern.agda) 的 `Components` 逐项记录赋型和转换。下一项的类型已经代入转换后的前项。`Literal.packed` 和 `opened` 证明打包后再打开会恢复这些实参。`Eliminate.Supplied.agrees` 证明对任意后续环境，匹配该字面量和把同一批实参直接交给分支的结果一致。依赖结果沿重建等式运输。

[`expose((true, Bool, false, refl(false)))`](../../spec/conformance/cases/static/accept/eliminate-tuple-inferred.sp) 返回第二个位置给出的类型 `p.1` 中的值。`Inferred` 用 `Bool` 解释求解出的参数，逐项构造四个分量，证明内核投影得到 `false`，程序机输出相应的编码。回放核对函数的匹配表达式、返回目标和字段声明。尾部调用的隐式求解和静态断言由 Spore 检查，Agda 的闭合实例显式提供这组输入。

[倒序参数的闭合计算](../../spec/conformance/cases/static/accept/eliminate-tuple-inverse.sp)取 `p = (true, false)`，回调返回它的第二个参数。分支调用 `k(false, true)`，所以得到 `true`。`Order.Concrete` 同时给出内核函数、程序机闭包、结果和这一次输入的类型转换。编译器的 `replay:calls` 对照同一例子的函数定义、构造器和逐项检查记录，还核对 `Tagged`、`Payload` 所用的定义。`static selected` 让 Spore 在原文件中归约这个调用。这个静态断言由编译器独立检查。

**边界。** 任意动机是对内核中已经良型的 `C` 量化。可自动恢复的源码覆盖显式字段组、元组、二分构造器、布尔分支、按位置投影、部分透明类型族和开放回调。带标签的源码回放支持布尔首项或有两个构造器的首项决定第二项。类型程序可以选取声明中的常量或构造器内的一个小类型。它的源码表示仍限于这个片段。[程序证明](#递归调用也可以是分支的结果)覆盖任意层的顺序守卫和保持字段的递归调用。将这些规则用于依赖字段本身的任意嵌套解构、递归改变字段的调用及任意多态类型程序仍待证明。Rust 解析与投影也仍在可信边界内。

## 其他限制图

上面的宇宙从代码生成限制。给定一张外部限制图时，也可以分别检验它能否形成所需的函数。以下结果各自注明所用的额外结构。

### 保留外部的映射和路径

[Directed.Chart](Directed.agda) 要求外部作用保持恒等和复合，并且只用于比较边界的新鲜坐标不改变外部作用。由[内部高阶截面](../README.md#内部依赖运行时箭头)处理填充坐标，保留原图的不可逆映射。

- [Free](Free.agda) 的自由图允许高阶顶点和边，链长不限。[Cubical.FreeProduct](../Cubical/FreeProduct.agda) 用每条生成边的比较路径构造依赖积，抽象与应用往返保留路径本身。[Cubical.DirectedArrow](../Cubical/DirectedArrow.agda) 将它用于运行时箭头。[Cubical.Merging](../Cubical/Merging.agda) 每步把两个布尔实参合并到 `false`，并引入没有原像的 `true`。填充后仍能分辨应用结果相同而比较路径不同的函数。
- [Matching](Matching.agda) 每次增加一层索引，每个新位置投向下方每个位置的路径都要给出同一个投影。可增加任意有限层，每层的索引可以有高阶路径。[MatchingArrow](MatchingArrow.agda) 递归构造依赖积和程序，保留所有分支汇合时的约束。[Cubical.Diamond](../Cubical/Diamond.agda) 中两边同时取反可以补齐菱形，只在一侧取反则不行。关于用匹配对象处理依赖类型，参见 [Shulman](https://arxiv.org/abs/1203.3253) 以及 [Kapulkin 与 Lumsdaine](https://arxiv.org/abs/1808.01816)。这里的分层图只处理上述形状。

[ConnectedLimit](ConnectedLimit.agda) 和 [TraceLimit](TraceLimit.agda) 允许任意连通图上的高阶返回值。控制树是集合，连通性让整张图的控制树统一。每个返回位置的标签连同每条边上的比较路径一起组成极限。因此每一层观察和完整程序都与这种极限交换。若图不连通，两个分支可能连第一条命令都不同。

### 什么情况下可以填任意外部盒子

[ProgramKan.Theorem.For](ProgramKan.agda) 对任意给定的线 B 证明 `Kan B` 与 `Kan (Program B)` 可相互推导。从 B 出发，对固定控制树的各个返回位置填充。反向只取立即返回的树及其指定位置。后者是从填充操作构造另一个填充操作，未运行任意程序。

对[一般局部读数](ProbeTypes.agda)，去掉默认值和固定点操作，可以更精确地解释裸盒子的障碍。

1. [ProbeTest](ProbeTest.agda) 证明，固定填充方向的载体且允许任意环境代入时，`Raw A` 等价于 `AnchoredAt A`。共享类型中保持一整张读数表的自环必须同时保持该纤维里的每一张表。必要性通过增加两个名字构造[四边测试](FourEdges.agda)。只检查单条读数是更强的要求，[Marked](Marked.agda) 给出了区别。
2. [Axis](Axis.agda) 允许读数随填充坐标变化。[FrozenProbe](FrozenProbe.agda) 把统一运输与补出不同坐标处的读数联系起来。在探测用的变量集有限时，[FibrantProbe](FibrantProbe.agda) 的 `Admits` 恰好要求所有名字代入后的 Kan 填充和每个局部读数都[能在实际立方体上实现](Observed.agda)。任意多环境名字仍然可用。若 A 满足这个条件，且每次代入后在实际实参上的返回族都满足它，纯依赖积和运行时箭头也满足它。[Hidden](Hidden.agda) 和 [CornerProduct](CornerProduct.agda) 分别说明漏掉不可见实参和只在原作用域检查的风险。
3. [ReturnProduct](ReturnProduct.agda) 把某个协议下运行时箭头的 Kan 条件化为一族纯依赖积的 Kan 条件。任意指定 `s : (x : Z) → Tree`，把输入扩为 `(x , l)`，其中 `l : Leaf (s x)`。若量化所有小协议，则充要条件也可用所有按集合索引的回复族表达。必要性只需一次请求后立即返回的树。
4. [UniverseBoundary](UniverseBoundary.agda) 给出不封闭的实例。参数和每个实际返回族都通过检查，依赖和仍可能失败。即使某个分类器解码出的每个类型都通过检查，分类器本身也可能失败。这解释了为何单一宇宙的正面结果从开放项构造边界。

## 适用范围

**已证明的范围。** 在本文构造的分层宇宙中，依赖运行时箭头对开放项的相容边界有完整的 Cartesian 填充，包括限制、代入后重算、新生效的侧面和对角线。协议固定且小，命令类型是集合，单次计算的返回类型在各观察深度保持一致。返回族仍可随实参和填充坐标变化。[隔离证明](#从类型推导得到隔离)针对所列的有类型观察者。[D-kan](../../spec/glue.md#d-kan) 的计算律在这里由 Agda 等式见证。

要把这些结论推广到现行内核，建议先补上从检查结果到模型推导的翻译。

| 环节 | 已有的起点 | 还需证明 |
| --- | --- | --- |
| 1. 从检查结果得到推导 | [SourceClauses](SourceClauses.agda) 拆分已赋型表达式。[嵌套调用](#嵌套调用和转换判定)按前缀检查参数，递归构造实参和各子句的赋型推导，关联原声明和代入后的函数体。[依赖消去](#依赖字段和消去动机)处理开放动机及字段前缀。[递归返回](#递归调用也可以是分支的结果)在嵌套守卫下选择分支，[同时代入](#递归改变依赖参数时如何检查返回类型)可以更换依赖字段、回调和类型族的参数。 | 把[原文复核](#直接从原文复核)扩展到一般声明环境、名字解析与纯度检查，处理依赖前次结果的递归请求、任意依赖模式和自定义度量。 |
| 2. 普通转换与投影 | [BoundaryView](BoundaryView.agda) 验证视图和重定型。[转换判定](../Inference/Conversion.agda)覆盖选定一阶表达式。[逐位置比较](ExpressionAudit.agda)连接开放内核解释，区分不可转换与深度不足。[透明展开](#跨模块展开哪些定义)核对客户端权限及定义体请求。 | 把一般记录、归纳消去、类型导向的转换、递归展开和头归约步数与实现逐步对应。全语言的规范化和判等完备性仍是独立问题。 |
| 3. 一般依赖侧面 | [SourceFibre](SourceFibre.agda) 允许只在指定顶点有类型的侧面。初值来自纯函数应用，相交分支共享局部声明。 | 对任意有类型的初值和不同局部声明，构造交集上的比较及其代入律。必须保留实际索引路径上的运输，单凭依赖对相等不够。 |
| 4. 运行时与资源 | [StrictProjection](StrictProjection.agda) 保留取得维度函数的求值次序。[Observers](Observers.agda) 排除在所给语言中纯粹地取出任意计算的返回值。 | 将这些定理与完整求值、擦除、纯度多态以及可变引用、缓冲区和主机句柄的语义接合。分别证明拟开放的操作仍保持隔离。 |

**已有反例的两种推广。** [RawBoundary](RawBoundary.agda) 给出 `Unit ~> Type` 上不可填的裸盒子，任意选择的外部比较路径需要额外的相干条件。[ObserverWalls](ObserverWalls.agda) 中的 `Path.induct` 在反身处与基例有路径相连，局部读数却可不同。把这条路径直接提升为定义等式会破坏当前解释。

对于[外部限制图](#其他限制图)，已证明的嵌入与填充保持定理有各自的结构前提。任意外部图连同指定填充能否嵌入此宇宙，仍没有一般定理。

[现行纯度规则](../../spec/semantics.md#s-purity)和[路径规则](../../spec/semantics.md#s-path)继续排除含 `~>`、纯度未确定为 `Pure` 的箭头、`Ref`、`ByteBuffer` 或 `HostHandle` 的类型参与立方操作。`Id` 仍可用于这些类型。模型定理没有向源码开放强制执行、运行时函数外延或 η 归约。
