# 语义

文档规定语义。具体语法识别以 [Ohm 文法](grammar/spore.ohm)为准，结构解释见[语法正文](syntax.md)。规则 ID 与状态登记在 [rules.toml](rules.toml)。实现给出观察，套件对照案例预期判定；冲突须按[分诊流程](conformance/README.md#证据分诊与特殊上下文)处理。某条规则只有在单独形式化后，才会明确把权威移交给对应形式源。

静态合法性与动态行为是不同判断。类型判断成功不表示求值得到某个结果。

## 覆盖范围

当前基础子集覆盖整数、布尔和字符串类型、绑定、函数与应用、记录、归纳分支、成员字段选择、模式匹配，以及基于 Nat 的结构递归。这里给出了这些构造的静态规则、动态规则和跨层要求。

基础子集的文件级具名值使用 `static` 绑定，函数体和表达式块中的局部值使用 `let`。该子集不含运行时计算（`~>`）、一般良基递归、宇宙多态、`Self` / `property` / `method`、默认解释、证明成员 / `axiom`、`~=` / `~~`、精化、泛型索引或嵌套模块系统。与其中部分构造相关的静态规则已作为 `documented` 登记，并在下文按概念归类；实现可以报告 `unknown`，不能将其判为符合或拒绝。

基础子集与已登记规则之外的构造，Ohm 只判定语法，语义覆盖由实现观察；[规则状态](../README.md#规范入口与权威范围)不等于形式化程度，不划分新的语言 profile。

## 公共语义对象

- **项**：字面量、名字、lambda、应用、记录构造、成员选择、`match`、块。
- **类型**包含预加载的 `Int`、`Rat`、`Scalar`、`Str`、`Option`、`Byte`（`= numeric.U8`），`numeric` 模块中的机器数字 `U8`、`U16`、`U32`、`U64`、`I8`、`I16`、`I32`、`I64`、`F32`、`F64`，函数类型 `A -> B`，以及普通记录类型和归纳分支类型。标准环境的 `Bool` 是 `builtin` 定义的归纳类型。
- **值**：整数、有理数、Unicode 标量、定宽机器整数、浮点数、布尔、字符串、闭包、记录，以及分支构造项。
- **上下文**：名字到类型（静态）或名字到值（动态）的有限环境。
- **Nat**：用户给出的 `type Nat { cases { ... } }`，在 `cases` 中声明 `Zero;` 与 `Succ { field previous: Nat; }`。无后缀的十进制与进制整数字面量属于 `Int`，不自动变成 `Nat` 构造项；各类数值字面量与后缀的类型规则见 [S-numeric-literals](#s-numeric-literals)。

## 静态语义

### 表达式上下文与元组约定

类型注解与类型值使用普通表达式语法；注解是否得到合法类型仍须静态检查。类型别名在结果块中使用 `let T = expression;`，在容器侧使用 `static T = expression;`，不产生新名义类型。`static X = n + 1;` 可以只是普通值绑定；名字大写不改变其类型。

元组的表面结构、参数列表和元数由 [G-tuples](syntax.md#g-tuples) 规定。`()`、`(a,)`、`(a, b)` 构造对应元数的元组表达式，不能仅凭注解上下文或额外分组就将它们视为元组类型。零元组类型写作 `(:)`，单元素类型写作 `(: A,)`，多元素类型写作 `(: A, : B)`，依赖字段可以命名。`(:): Type@<0>`、`(): (:)`，零元组记号固定指向标准库声明。`(:)` 展开为普通空记录类型 `builtin.Unit`，`()` 展开为 `builtin.Unit {}`。空记录 η 给出任意 `x: (:)` 与 `()` 的定义相等，局部同名类型仍有自己的声明身份。分组 `(a)` 不创建元组。元组从左到右严格求值各分量。即使直接用元组模式消去，也先构造整个主语，再按 [S-match](#s-match) 和 [D-if](#d-if) 匹配。

内置 `Unit` 与用户另外声明的同名 nominal 记录是独立结构；无隐式转换。函数实参数量与元组元数分开：零参调用 `f()` 不等于 `f(())`，一个元组实参不会自动拆成多个实参。模式中的 `_` 不引入绑定；新名字模式必须写 `let name`；命名的零字段构造器必须用花括号。

### S-holes

表达式 `_` 请求推断器根据上下文求解；`@{}` 则明确保留待完成义务。显式 hole 可以记录当前位置的上下文与预期类型，但不能仅因类型可推断就自动填为一个实现。每次出现独立，不参与名字解析，也不跨位置统一。当前没有命名 Hole 或内部载荷语法；工具可按源码位置标识目标，但不得据此共享解。

在普通统一确定期望类型后，若表达式 `_` 的目标是条件证据、其反证或显式无构造子的类型，按 [S-condition-evidence](#s-condition-evidence) 合成。例如 `use_nonzero(x, _)` 的第二个实参可以取自当前匹配臂。未解请求使完整程序被拒绝；多个合法证明按该规则选取，不改变普通统一的唯一性要求。`@{}` 始终保留义务。

含显式 hole 的稿件可以通过语法识别并作为未完成文档保存；它不能作为完成的定义、可运行产物或已检查证明被接受。实现尚不支持这些义务时可以报告 `unknown`，但不能用 hole 构造任意类型的已验证项。该规则为 `documented`；当前语法检查器不实现求解、完整性检查或证明验收。

### S-list-literals

列表字面量构造标准库的有限、有序归纳族 `List[A]`。其参数 `A` 是元素类型；`Empty` 是无字段分支，`Item` 有 `value: A` 与 `rest: List[A]` 两个公开字段。这个严格正归纳定义使用普通 MLTT 类型形成、构造与消去规则，不增加内核原语。字面量的类型总是 `List[A]`，包括空列表和单元素列表，不暴露某个分支类型作为推断结果。

预加载的 `List` 与显式导入后的 `builtin.List` 指向同一声明。列表字面量的展开固定引用该声明的两个构造器。透明别名保留其名义身份；局部定义的同名类型即使具有相同的分支与字段，也不能截获字面量。

类型检查先为整段列表建立一个共同的元素类型约束：

1. 有期望类型时，若它经通常的透明展开得到标准 `List[A]`，就以 A 检查每个元素。绑定注解、字段类型（包括[精化引入](#s-refinement-intro)的基础字段）、函数参数和返回注解均可提供这种期望；元素的已核验分支注入等普通类型检查规则保持适用。
2. 没有期望类型时，引入待解元素类型 `?A`，收集全部元素对它的约束，再求解得到 `List[A]`。嵌套空列表的未知量可以等待同一表达式中的其他元素提供约束；不得只因首个元素是空列表就提前拒绝。
3. 空列表本身只提供 `List[?A]` 这一形状。完成所在定义的静态检查时仍有未确定的元素类型，须要求类型注解；不默认选 `Int`、任意顶类型，也不因空列表自动引入泛化规则。
4. 约束矛盾时静态拒绝；不会为异质元素自动合成联合类型、搜索任意共同父类型或插入未声明的转换。目标 A 已明确时，按既有规则逐项检查；目标无法确定时由程序补充注解。

```spore
static words = ["run", "repo"];                 # List[Str]
static empty: List[Str] = [];                    # 上下文确定 Str
static nested = [[], ["run"]];                  # List[List[Str]]
static Names = List[Str];
static aliases: Names = [];                     # 透明别名保留标准 List 身份
fn no_arguments() -> List[Str] { [] }
```

`static missing = [];` 和 `static missing = [[]];` 都缺少元素类型约束；`static mixed = [1, "run"];` 的元素约束冲突。列表字面量始终选择标准 List，不根据期望类型改为 Array、Vec 或用户自定义容器。声明头和后缀中的方括号仍遵守 [S-generic-inference](#s-generic-inference)。

本规则与 D-list-literals 登记为 `documented`；符合性案例描述类型和结果要求，不表示本仓库已经实现推断、标准库装配或 MLTT 内核验证。

### S-array

[核心契约](contracts/builtin.sp)中的 `Array[A]` 是[与 A 同层](conformance/cases/static/accept/array-index.sp)的普通记录类型，公开字段为 `length: Int` 和 `get_or: (index: Int, fallback: A) -> A`。`Array.from_list[A]` 是 `pub open fn`，将 `List[A]` 转为 `Array[A]`，不增加原语或隐式转换。对已知的有限列表和整数下标，长度和取值按 [D-array](#d-array) 的方程计算，可用于定义相等。[列表字面量](#s-list-literals)[不能直接赋给数组](conformance/cases/static/reject/array-list-literal.sp)。即使下标已知有效，[备用值](conformance/cases/static/reject/array-fallback.sp)仍须符合 A。

### 绑定与应用

#### S-principal-type

在固定的上下文、参数及层级实例下，完成展开的项有唯一的主类型，按定义相等比较。值名字使用声明或推断得到的类型。[重载集](#s-overload)只参与静态选择，选定并展开的应用按本规则取得主类型。对仍需期望类型的源码（如空列表或未标参的 lambda），这条规则不保证可以脱离上下文推断类型。

检查同一项的其他判断时，可以使用定义相等。若需已核验的子类型转换或[默认解释](#s-interpretation)，展开结果显式包含对应的转换或函数应用，原项保留自己的主类型。独立断言、成员同名、字段形状和声明顺序都不能给它增加一份无关的主类型。

例如 `Nat` 由类型形成规则确定宇宙，`Nat.additive` 和 `Nat.multiplicative` 是分别定义的结构值。给定 `m: Monoid` 和 `as type = carrier;`，注解 `x: m` 中的类型是 `m.carrier`。单独绑定 `let n = m;` 得到的 n 仍具有类型 Monoid。详见[两种运算](conformance/cases/dynamic/ok/named-monoids.sp)。

#### S-bind

局部词法绑定 `let name: T = e` 只允许在函数体和表达式块中，要求 `e` 具有类型 `T`，并把 `name` 加入当前词法上下文。缺少注解时使用 `e` 的推断类型。该名字只在这个块及其嵌套词法作用域内可用，不能标注外部可见性，也不成为容器的可选择成员；返回其值或由闭包捕获不等于导出这个名字。

容器侧的 `static name: T = e` 使用相同的初值类型检查规则，但名字属于容器成员域。lambda 若有函数类型注解，参数按该注解检查函数体。块内的 `e;` 按顺序执行并丢弃结果。末尾表达式决定整个块的类型，只有声明或语句的非空块具有 `Unit` 类型。

#### S-app

普通数学函数 `A -> B` 对每个合法输入都必须纯、终止并返回 B 的值。具名函数、lambda、函数 field 和绑定接收者的方法都遵守同一约定，包括它们调用的回调。递归须有良基依据。无法保证终止或执行运行时可变与宿主操作的调用必须使用运行时箭头 `~>`（或满足约束的 `-[p]->`，见 [S-purity](#s-purity)），不能隐式当作纯箭头使用，也不能进入类型、证明或定义归约。所有箭头都须满足 [S-safety](#s-safety)。

被调用者是[具名重载集](#s-overload)时，先选定唯一目标。普通应用 `f(a1, ..., an)` 先取得 f 的函数类型，再检查参数组、实参个数和依赖类型。若 f 本身不可调用，按 [S-interpretation](#s-interpretation) 检查被调用位置。将 `Int`、`Bool` 或 `Str` 当作函数调用属于类型错误。

后续形参的类型和返回类型使用已经检查的实参。例如 [`deliver[B, D, C](tail, x, p, q, k)`](conformance/cases/static/accept/recursive-dependent-arguments.sp) 的指标变成 `i = latest(tail, x)`，依次要求 `p: B(i)` 和 `q: D(i, p)`，结果为 `C(i, p, q)`。若[改传旧的 `seed`](conformance/cases/static/reject/recursive-dependent-wrong-seed.sp)，检查 `p` 时就无法完成转换。代入不捕获[返回类型内部的模式绑定](conformance/cases/static/accept/recursive-index-guarded-substitution.sp)。

在[同时更换字段和回调的调用](conformance/cases/static/accept/recursive-dependent-substitution.sp)中，令 `i = latest(tail, x)`。传入 `p′ = change(i, p)` 后，下一项要有类型 `D(i, p′)`。`move(i, p, q)` 满足这个要求，[原来的 `q`](conformance/cases/static/reject/recursive-dependent-stale-field.sp) 不一定满足。后续函数的返回类型也要代入前面传入的新函数。若分支直接返回该调用，即使各项都能单独通过检查，[整个调用的结果](conformance/cases/static/reject/recursive-dependent-stale-result.sp)仍须与分支要求的类型相容。

[只更换中间的类型族](conformance/cases/static/accept/recursive-dependent-mixed-families.sp)时，传入 `(i, a) => D(i, change(i, a))`。回调的第三项随之改为 `b: D(i, change(i, a))`。虽然回调的结果仍为 `C(i)`，也必须重新检查参数类型。[原来的回调](conformance/cases/static/reject/recursive-dependent-stale-domain.sp)只接受 `D(i, a)`，可用 `(i, a, b) => k(i, change(i, a), b)` 适配。

递归调用与普通调用一样保留实参的词法作用域。例如 [`down[n ~= n](tail, x, refl(n))`](conformance/cases/static/accept/recursive-generic-caller-index.sp) 中，类型实参引用调用者的 `n`。传入 `x` 只实例化被调用者的形参，不能据此[改用 `refl(x)`](conformance/cases/static/reject/recursive-generic-captured-index.sp)。同理，[传入 `i => F(n)`](conformance/cases/static/accept/recursive-dependent-pullback.sp) 时，新回调对任意 `i` 都应返回 `F(n)` 的元素。

[递归结果参与后续计算](conformance/cases/static/accept/recursive-return-chain.sp)时，先按递归调用的实参得到 `y: C(n, p)`。令 `d = prove(n, p, y)`，则 `more(n, p, y, d)` 的类型是 `E(n, p, y, d)`。在后续调用中可把 `d` 展开为它的定义。[改传 `choose(n, p, y)`](conformance/cases/static/reject/recursive-return-stale-index.sp) 虽然也能得到 `D(n, p, y)` 的元素，已有的 `E` 证据却未必适用。

[在 `step(n, fold(tail, n, …))` 中](conformance/cases/static/accept/recursive-return-direct.sp)，子调用要满足 `step` 对第二个实参的要求 `C(n)`。[把子调用的指标换成 `1`](conformance/cases/static/reject/recursive-return-wrong-index.sp) 后，不能对任意 `n` 把 `C(1)` 转换为 `C(n)`。

分支要求的类型约束分支的最终结果。在[交换两个回调的递归](conformance/cases/static/accept/recursive-return-changed-motive.sp)中，子调用返回 `C(n, next(n))`，后续的 `step` 才返回 `C(n, first(n))`。[直接返回子结果](conformance/cases/static/reject/recursive-return-final.sp)或[在内层参数位置用错指标](conformance/cases/static/reject/recursive-return-inner-domain.sp)都无法完成转换。

在[同一分支的两个递归调用](conformance/cases/static/accept/recursive-siblings-dependent.sp)中，分别按各自的实参实例化结果。即使两个结果同属 `C(n)`，依赖其中一项的证据仍需按实际传入的值检查。例如[左右子树各自返回一个值](conformance/cases/static/accept/recursive-result-binary-tree.sp)时，最后一个参数要求 `D(n, b, y)`。[把证明中的 `y` 改成 `x`](conformance/cases/static/reject/recursive-result-other-child.sp) 后，需要这两个指标可以转换。仅有 `x: C(n)` 和 `y: C(n)` 不足以完成这次转换。

#### S-overload

[G-overload](syntax.md#g-overload) 声明一个封闭的候选集合。只收集显式列出的表达式，按声明处的词法环境解析并保留声明身份。名字在整个所在作用域可见。前置引用仍须满足局部变量的作用域和初始化要求。普通 `fn` 各自绑定一个函数值，同名定义不能自动组成候选集。

具名集合按 [S-container-scope](#s-container-scope) 和 [S-visibility](#s-visibility) 查找。[通过模块名限定访问](conformance/cases/static/accept/overload-directory.sp)保留原集合和候选身份，公开集合不单独导出候选名字。禁止同域追加或合并，包括[导入冲突](conformance/cases/static/reject/overload-import-conflict.sp)。内层绑定[整体遮蔽](conformance/cases/dynamic/ok/overload-shadow.sp)外层名字，[匹配失败](conformance/cases/static/reject/overload-closed-shadow.sp)也不回到外层。变更公开集合可能改变调用的选择或引入歧义。

集合名仅可直接接显式实参组，或作为[运算符登记](#s-operator)的完整目标。分组括号透明。集合本身没有函数值、主类型、层级或隐式参数，不能[赋给带注解的绑定](conformance/cases/static/reject/overload-expected-function.sp)、[传作回调](conformance/cases/static/reject/overload-as-callback.sp)、用作 `as fn` 的定义或直接[嵌套为候选](conformance/cases/static/reject/overload-nested.sp)。可用 `text => open_dir(text)` 包装调用，也可直接传入具体函数。

即使没有使用点，也须在声明处检查每个候选可调用，并确定一组有序的显式输入类型。允许引用外层参数或[显式实例化](conformance/cases/static/accept/overload-explicit.sp)，如 `keep[A]`。若仍需本次调用才能[推断输入](conformance/cases/static/reject/overload-unfixed.sp)，或组内[后项输入依赖前项实参](conformance/cases/static/reject/overload-dependent-input.sp)，拒绝登记。[结果依赖实参](conformance/cases/static/accept/overload-dependent-result.sp)合法。按定义相等比较，含[透明别名](conformance/cases/static/reject/overload-alias-duplicate.sp)在内的相同输入组不得重复。返回类型、纯度、擦除标记和源码顺序均不能区分这些项。

选取依赖外层参数的成员时，先按 [S-associated-function](#s-associated-function) 确定容器实参并代入，再检查输入组唯一性。例如候选输入分别为 `A` 和 `Int` 时，[`Box[Str].classify`](conformance/cases/dynamic/ok/overload-container.sp) 可用，[`Box[Int].classify`](conformance/cases/static/reject/overload-container-collision.sp) 因输入重合而拒绝。

具名调用和匿名运算符候选共用以下选择规则。

1. 先保留显式实参数量相同的项。[`calc()`、`calc(())`、`calc((7, 3))`、`calc(7, 3)`](conformance/cases/dynamic/ok/overload-arity.sp) 分别提供零、一、一、两个实参。元组不拆包。
2. 独立取得每个实参的[静态主类型](#s-principal-type)，保留分支、精化和参数身份。类型不确定时须补注解或直接调用具体函数，不能从候选签名或[期望结果](conformance/cases/static/reject/overload-no-result-search.sp)反推。
3. 按三个阶段筛选，后一阶段仅在此前各阶段均无可行项时进行，每个阶段的可行项须恰有一项。(a) 各位置都定义相等的输入组。(b) 各位置定义相等或有已核验 `<:` 上行转换的输入组。(c) 精化基底：记 `base(P)` 为沿 [`refines`](#s-record-projection) 逐层剥离精化记录后的基础类型（不剥离 `as super` 或其他字段），各位置的实参主类型与 P 或 `base(P)` 定义相等、或可上行到其一。[没有匹配](conformance/cases/static/reject/overload-unbounded.sp)或某阶段[多个可行项](conformance/cases/static/reject/overload-ambiguous.sp)均为静态错误，包括[同一基底上的两个精化候选](conformance/cases/static/reject/overload-refinement-base-ambiguous.sp)。不比较转换次数或路径长短。
4. 选择不求值，不搜索同名成员、`as type`、`as fn` 或证明，也不以期望类型、纯度和源码顺序消歧。阶段 (c) 只比较类型，不尝试构造精化证据。选定后按 [S-app](#s-app) 检查一次普通应用，包括隐式参数、结果、[精化引入](#s-refinement-intro)、证据、纯度和擦除。失败即拒绝，[不回退](conformance/cases/static/reject/overload-no-fallback.sp)到其他候选。因此增加或删除引理只影响已选目标的检查结果，不改变选中的目标。

只有一项的集合也遵守以上步骤。例如 `overload divide { Int.divide; }` 在阶段 (c) 选中 `Int.divide`，再由 S-app 检查 `2` 的非零证据，[`divide(6, 2)`](conformance/cases/static/accept/overload-refinement-base.sp) 与直接调用 `Int.divide(6, 2)` 一致。预设的 `/` 为 `{ Int.divide; Rat.divide; }` 重载集，`6 / 2` 同样在阶段 (c) 选中 `Int.divide`。

在[泛型正文](conformance/cases/dynamic/ok/overload-definition-site.sp)中，按定义处的约束完成选择。`T <: Int` 只支持将 `T` 上行到 `Int`。此后即使代入 `Int.NonZero`，也只代入已选定的应用，不重新选择。展开结果参与普通的依赖、[终止性](#s-termination)、[纯度](#s-purity)、[擦除](#s-erasure)、定义相等和[动态求值](#d-app)检查。内核无需候选集合或运行时派发。

#### S-operator

按 [G-precedence](syntax.md#g-precedence) 为每个普通运算符的出现点找到唯一登记并完成分组。目标中的名字、成员和运算符在登记处解析。使用处的同名绑定不能捕获目标。前置登记仍须满足作用域和初始化要求。登记本身不求值。固定关系 `<:`、`~=`、`~~` 按各自的规则解释。

`prefix` 需要一个显式输入，中缀需要两个。即使没有使用点也须核验元数。目标为具名或匿名重载集时，[所有候选](conformance/cases/static/reject/overload-mixed-operator.sp)均须满足对应元数。对已经分组的操作数按 [S-overload](#s-overload) 选择，再展开为普通调用。例如 [`mul(v, k)` 与 `v * k`](conformance/cases/dynamic/ok/overload-operators.sp) 选中同一个缩放函数。调换输入顺序或给出两个向量可以选中不同的函数。

单个可调用表达式 `f` 把 `-x` 或 `x + y` 直接展开为 `f(x)` 或 `f(x, y)`，此处符号仅作示例。`f` 可以是函数名、结构字段、lambda 或其他可调用的表达式。直接按 [S-app](#s-app) 检查，包括隐式参数推断、上下文检查与精化构造。例如 `6 % 2` 直接调用 `Int.remainder`，`6 / 2` 按上条选定后调用 `Int.divide`。

#### S-safety

语言不允许运行时失败。每个原语都必须在声明的输入域内给出契约规定的行为。调用方须在静态检查时满足其前置条件，不能将未证义务推迟为运行时断言、陷阱或异常。此规则同样约束运行时箭头 `~>`、回调、默认值和类型中的计算。`Runtime` 允许外部副作用、运行时可变状态与发散，但不允许未定义行为或运行时崩溃。可预期的错误可以作为普通返回值表示，例如 `Either[Error, A]` 或自定义 `Result[A]`。需要按下标访问时，须有合法下标的证据，或检查范围并在越界时返回约定的值。

先检查完整程序，再做擦除、常量折叠和死代码消除。即使结果未使用、实参标有 `erased` 或分支不会执行，其中的表达式仍须在相应局部环境中通过检查。缺少证据即静态拒绝。不得通过先执行未满足前置条件的原语来决定类型或完成证明。

生成可执行入口和导出时，沿调用、捕获、记录、类型转换和证明依赖核实所有安全前提，包括排除不可达分支的依据。函数可使用签名中的前提，实际调用须逐项兑现。即使证据会擦除，也不能用未经证明的 [公设](#s-axiom) 或未解洞为可执行计算担保。与这些义务无关的纯逻辑公设仍可擦除。

物理副作用与原生接口由[所选平台](#s-platform)的宿主承接。应用可直接调用平台公开模块，也可接收普通能力记录（如只读文件句柄记录）。宿主传入的实参和返回值也须满足签名与精化约束。宿主违约、资源耗尽或实现崩溃均不属于语言结果。

#### S-integer-model

`builtin.Int: Type@<0>` 仍是原语类型。按 [S-primitive](#s-primitive) 登记 `builtin.Int` 中的 `of_nat`、`neg_succ` 和 `induct`。记 P(n) 为 `Int.of_nat(n)`，N(n) 为 `Int.neg_succ(n)`，其中 n 属于 `Nat`。P(n) 表示 n，N(n) 表示 −(n+1)。两种形式不相交，P(0) 是唯一的零。P 和 N 只用于描述计算，不引入可命名的分支类型、构造模式或 `Nat` 到 `Int` 的隐式转换。

给定 `C: Int -> Type@<v>`、`p: (n: Nat) -> C(Int.of_nat(n))`、`q: (n: Nat) -> C(Int.neg_succ(n))` 和 `x: Int`，`Int.induct(C, p, q, x)` 的类型为 `C(x)`。在 P(n) 上归约到 p(n)，在 N(n) 上归约到 q(n)，即使 n 仍是变量。对符号未知的中性 x 保留消去项。两臂不接收递归假设，分支内按需使用 `Nat.induct`。将两臂分别取为 P、N 可[证明重建](conformance/cases/static/accept/integer-computation.sp)，这条等式不参加定义归约。

按 [S-operator](#s-operator) 选定后，预设整数的 `+`、`<=`、`<`、`>=`、`>` 依次调用 `Int.add`、`Int.le`、`Int.lt`、`Int.ge`、`Int.gt`。这些成员是纯全的普通定义。按声明身份解析后才适用这些规则，同形的用户定义仍按自己的正文检查。对已保存的两个输入，`lt(x,y)` 取 `le(y,x)` 的布尔反，`ge(x,y)` 计算 `le(y,x)`，`gt(x,y)` 计算 `lt(y,x)`。

下列是源码展开所得的计算方程。S 为自然数后继，A、B、D 分别简写 `Nat.plus`、`Nat.le` 与私有的 `Int.difference`。A 和 D 先消去第二个参数，B 先消去第一个参数。整数加法和非严格比较先消去左操作数，再消去右操作数。所需的消去卡住时保留该项，不能按代数恒等式继续改写。

| 项 | 归约结果 |
| --- | --- |
| A(a,0)，A(a,S(b)) | a，S(A(a,b)) |
| B(0,b)，B(S(a),0)，B(S(a),S(b)) | true，false，B(a,b) |
| D(a,0)，D(0,S(b))，D(S(a),S(b)) | P(a)，N(b)，D(a,b) |
| P(a) + P(b)，N(a) + N(b) | P(A(a,b))，N(S(A(a,b))) |
| P(a) + N(b)，N(a) + P(b) | D(a,S(b))，D(b,S(a)) |
| P(a) ≤ P(b)，N(a) ≤ N(b) | B(a,b)，B(b,a) |
| P(a) ≤ N(b)，N(a) ≤ P(b) | false，true |

例如 P(n) + 1 归约到 P(S(n))，N(0) + 1 归约到 P(0)，N(S(n)) + 1 归约到 N(n)。对中性整数 x，[x + 0 与 x](conformance/cases/static/reject/integer-neutral-zero.sp) 不能只靠 `refl` 互换。闭项与整数字面量的对应见 [D-lit](#d-lit)。

#### S-integer-division

按 [S-operator](#s-operator) 展开预设的整数 `x / y` 和 `x % y` 后，分别按 `builtin.Int.divide(x, y)` 和 `builtin.Int.remainder(x, y)` 检查。两者的输入为 `(Int, Int.NonZero)`，结果为 `Int`，调用纯且终止。此规则只约束这两个整数原语及其预设记号。

`Int.NonZero` 是 `Int when Int.is_nonzero(self)` 的透明别名。按 [S-refinement-intro](#s-refinement-intro) 和 [S-condition-evidence](#s-condition-evidence) 检查同一稳定除数的证据。非零常量、已有的精化值，以及 `if Int.is_nonzero(y)`、[`if y != 0` 的成功分支和 `if y == 0`、`if 0 = y` 的失败分支](conformance/cases/static/accept/nonzero-negation.sp)中的 y 都可使用。求值一次后保存的 y 供检查与计算共享。裸 `y: Int` 不能单独满足要求。基础子集可直接判定闭整数除数，无需用户写出精化类型。

没有非零证据的调用（包括普通的 `1 / 0`、`1 % 0`）在求值和定义归约前都必须静态拒绝，包括[类型位置](conformance/cases/static/reject/divisor-type-level.sp)和[擦除实参](conformance/cases/static/reject/erased-input-division.sp)。在[矛盾的分支环境](conformance/cases/static/accept/divisor-unreachable.sp)中，非零条件归约为 `Empty` 时可使用该环境中的空类型证明，与其他精化相同。不得因除数已知为零而对直接调用另加否决，也不为零除数定义计算结果。可执行性仍须核验[安全前提](#s-safety)。已满足前提但操作数尚未确定的项可保持中性。对非零除数 d，`Int.division_valid(x, d)` 同时判定商余方程和余数的两个界。给定这一次检查为真的证据，`Int.division_equation` 和 `Int.remainder_bounds` 分别提取用整数 `==` 表达的方程证据与范围证据。[显式引理](conformance/cases/dynamic/ok/division-evidence.sp)不引入公设，也不允许对中性实参无条件假定检查成功。闭整数的计算见 [D-lit](#d-lit)。

#### S-numeric-literals

数值字面量按无后缀理论值与带后缀机器字面量分别确定类型，无论当前作用域是否 `import numeric;` 或局部遮蔽了同名类型，带后缀字面量都固定解析到标准核心契约的规范类型身份：

- **理论默认字面量**：无后缀的十进制与进制（`0x`、`0o`、`0b`，忽略数字分隔符 `_`）整数字面量具有类型 `builtin.Int`。无后缀的十进制小数与科学记数法字面量（如 `0.1`、`1.0`、`1e0`、`1e-3`）具有精确有理数类型 `builtin.Rat`。两者都不按期望类型隐式切换为机器整数或浮点。
- **定宽机器整数字面量**：带整数后缀 `u8`、`u16`、`u32`、`u64`、`i8`、`i16`、`i32`、`i64` 时，主体必须为整数字面量（十进制或 `0x`/`0o`/`0b`；含小数点 `.` 或指数 `e`/`E` 时静态拒绝）。独立无符号字面量的数学值须落在 `[0, 2^w - 1]`，独立有符号字面量须落在 `[0, 2^(w-1) - 1]`，越界静态拒绝。
- **相邻负号机器字面量**：若未加分组括号的前缀 `-` 直接位于带 `i8`..`i64` 或 `f32`/`f64` 后缀的字面量之前，且当前词法作用域未用局部登记遮蔽预设前缀 `-`，整体按单一负机器字面量检查。带符号整数字面量按其负值校验区间 `[-2^(w-1), -1]`（因此 `-128i8`、`-32768i16`、`-2147483648i32`、`-9223372036854775808i64` 合法，而 `128i8`、`-129i8`、`-(128i8)`、`-1u8` 均静态拒绝）；浮点后缀整体取负（保留 `-0.0f32` 与 `-0.0f64`）。该规则只作用于紧邻带 `i*`/`f*` 后缀字面量的语法前缀 `-`，对变量或任意表达式 `x: numeric.I32` 写 `-x` 仍按普通运算符解析并拒绝。
- **机器浮点字面量**：带后缀 `f32`、`f64` 接受十进制整数、十进制小数与科学记数法字面量（拒绝 `0x`/`0o`/`0b` 进制字面量），分别具有类型 `numeric.F32` 与 `numeric.F64`。
- **未知后缀与模式匹配**：未登记的数字后缀（如 `1em`、`1foo`）静态拒绝。模式中只接受非负整数字面量，按字面量类型分别匹配 `Int` 或对应 `numeric` 定宽整数（`u8` 亦匹配透明别名 `builtin.Byte`），并在残余 `_` 分支提供与 [S-match](#s-match) 相同的 `when (k = s) ≡ builtin.Empty` 消去；小数、浮点后缀与越界字面量模式均静态拒绝。

#### S-rational

[核心契约](contracts/builtin.sp)的 `builtin.Rat: Type@<0>` 为表示有理数 `ℚ` 的 Kan 原语类型，与 `Int` 互异且无 `<:` 或隐式转换；显式构造使用 `Rat.of_int` 或 `Rat.of_pair(num, den: Int.NonZero)`。

`Rat.divide(x, y: Rat.NonZero)` 与预设 `/` 在 `Rat` 上要求 `Rat.NonZero`（即 `Rat when Rat.is_nonzero(self)`），按 [S-refinement-intro](#s-refinement-intro) 与 [S-condition-evidence](#s-condition-evidence) 核验分母非零证据（如 `1.0 / 0.0` 静态拒绝）。预设 `+`、`-`、`*`、`/`、`<`、`<=`、`>`、`>=`、`==`、`!=` 在 `Rat` 上依次调用 `Rat.add`、`Rat.subtract`、`Rat.negate`、`Rat.multiply`、`Rat.divide`、`Rat.lt`、`Rat.le`、`Rat.gt`、`Rat.ge`、`Rat.same` 及其布尔反。闭合 `Rat` 字面量与原语应用在定义相等时按 [D-rational](#d-rational) 的规范既约分母为正的对归约，含自由变量的开项保持中性。

#### S-scalar

[核心契约](contracts/builtin.sp)的 `builtin.Scalar: Type@<0>` 为表示 Unicode 标量值（`0x0000..=0xD7FF` 与 `0xE000..=0x10FFFF`）的 Kan 原语类型，与 `Int` 和定宽机器整数互异且无隐式转换。

`Str.scalars(text: Str) -> List[Scalar]` 与 `Str.from_scalars(xs: List[Scalar]) -> Str` 均为纯全原语函数。`Scalar.try_from_int` 与 `Scalar.try_from_u32` 返回 `Option[Scalar]`。闭合的 `Scalar.*`、`Str.scalars` 与 `Str.from_scalars` 应用按 [D-scalar](#d-scalar) 定义归约，含自由变量的开项保持中性。预设 `==`、`!=`、`<`、`<=`、`>`、`>=` 支持 `Scalar`。

#### S-machine-int

[数值核心契约](contracts/numeric.sp)声明八个定宽机器整数原语类型：无符号 `numeric.U8`、`numeric.U16`、`numeric.U32`、`numeric.U64` 与补码有符号 `numeric.I8`、`numeric.I16`、`numeric.I32`、`numeric.I64`。全部为 `Type@<0>` 的 Kan 类型，彼此之间及与 `Int` 之间均无 `<:` 关系，不提供记录构造、隐式拓宽／窄化或全局 `prelude.sp` 运算符登记。`builtin.Byte` 为 `numeric.U8` 的透明别名（`Byte ≡ numeric.U8`），不再携带精化字段。

为保证显式溢出契约与零运行时失败（[S-safety](#s-safety)），机器整数不提供裸 `add`、`subtract`、`multiply`、`negate`，有符号整数亦不提供裸 `divide`：所有可能溢出的运算均须显式选择饱和（`*_sat`）、回绕（`*_wrap`）或受检（`*_checked`，返回 `Option`）。无符号 `divide`/`remainder` 与有符号 `divide_sat`/`divide_wrap`/`remainder` 要求 `NonZero` 除数（`*_checked` 接受任意除数并返回 `Option`）。与 `Int` 的互转使用 `to_int`、`from_int_sat`、`from_int_wrap`、`try_from_int`；同宽有符号/无符号按位重解释使用 `from_signed_bits`/`to_signed_bits` 与 `from_unsigned_bits`/`to_unsigned_bits`；跨宽无损拓宽使用显式 `from_u8`..`from_i32`。闭合字面量与定宽原语应用按 [D-machine-int](#d-machine-int) 定义归约，含自由变量的开项保持中性。

#### S-float

[数值核心契约](contracts/numeric.sp)的 `numeric.F32` 和 `numeric.F64` 是两个独立的 `Type@<0>` Kan 原语类型，分别表示 IEEE 754 binary32 和 binary64。按 [S-primitive](#s-primitive) 核对声明身份；在模块内访问类型与函数名须显式 `import numeric;`，而 `f32`/`f64` 后缀字面量无需导入即可使用。没有记录构造或全局 `prelude.sp` 运算符。`Int`、`Rat` 与两种浮点数之间须[显式转换](conformance/cases/static/accept/float-explicit.sp)。

两个类型的所有契约函数均为纯全函数。按 [S-app](#s-app) 检查实参，二元算术与比较要求[两个输入同宽](conformance/cases/static/reject/float-mixed-width.sp)。位模式往返使用 `numeric.U32` 与 `numeric.U64`；除整数与跨宽转换外，另提供有理数桥接（`from_rat`、`from_rat_down`、`from_rat_up`、`to_rat`）、截断转整数 `to_int_trunc`、符号与极值操作（`abs`、`copysign`、`min_num`、`max_num`）及分类谓词 `is_nan`、`is_infinite`。浮点除法接受零除数，平方根接受负数，所有位模式都有定义，见 [D-float](#d-float)。`F32.from_f64_down` 与 `F32.from_f64_up` 是 `pub fn`，`gt`/`ge` 是 `pub open fn`，其余为原语。

检查定义相等时，浮点原语应用保持中性。即使输入已闭合、结果为 `U32`/`U64`/`Int`/`Rat`/`Bool`，也不能靠求值证明[位模式往返](conformance/cases/static/reject/float-opaque-bits.sp)或[有限性](conformance/cases/static/reject/float-opaque-finite.sp)。仍可按 [S-condition-evidence](#s-condition-evidence) 使用分支证据。数值比较 `same` 与 `Id`、`Path` 相互独立。对 `x: numeric.F32`，[`refl(x)`](#s-eq-refl) 总能构造 `x ~= x`，但[不能推出 `numeric.F32.same(x, x)` 为真](conformance/cases/static/reject/float-same-reflexive.sp)，因为 x 可能是 NaN。反过来，两个零数值相等，位模式仍可区分。

#### S-purity

Spore 不内建代数作用声明、处理器或通用续延机制，而是用单一的二值静态类别 `Purity` 严格区分纯全计算与一般运行时计算。`Purity` 与 [Level](#s-universe) 类似，属于独立的静态判断类别，不是类型宇宙，也不带宇宙层级。

- **原子与格结构。** `Purity` 只有两个常量原子 `Pure` 与 `Runtime`，满足 `Pure ≤ Runtime`。合并运算 `p \/ q` 构成交换、结合、幂等的二元并半格：`Pure \/ p = p`，`Runtime \/ p = Runtime`。
- **静态类别限制。** `[p: Purity]` 在隐式参数组中引入纯度变量，不得附加 `@<...>` 层级实参，也不得标记 `erased`。`Purity`、`Pure`、`Runtime` 和纯度变量只能在纯度箭头 `-[...]->` 和对应的显式泛型实参位置使用；不能构造、匹配、存储、返回或作普通类型／项别名（如 `static P = Purity;`、`let x = Pure;`、`field p: Purity;`、`fn f(p: Purity)` 或向 `[p: Purity]` 传入 `Int` 均静态拒绝）。
- **箭头形成与协变。** 在 `A: Type@<u>`、`x: A` 下 `B(x): Type@<v>` 且 `p` 为合法纯度表达式时，形成以下函数类型，`p` 不贡献额外的宇宙层级：

```text
((x: A) -[p]-> B(x)) : Type@<u \/ v>
```

`A -> B` 定义等价于 `A -[Pure]-> B`，`A ~> B` 定义等价于 `A -[Runtime]-> B`。函数参数逆变、结果协变，调用纯度按 `p₁ ≤ p₂` 协变（因此 `A -> B <: A ~> B`，纯函数可直接传入期望 `~>` 回调的位置）。省略结果注解时，由定义体推断类型与最小纯度；显式书写即约束定义体。构造闭包或取得绑定方法不执行函数体。求值被调用者、从左到右求值各实参、执行函数体三者的纯度取 `\/` 并；分支取所有静态可能分支的 `\/` 并。`[p: Purity]` 在调用处求解满足约束的唯一最小解（全纯为 `Pure`，含任一运行时调用为 `Runtime`），无约束时要求显式提供，不静默假设为 `Pure`。见[纯度多态](conformance/cases/static/accept/purity-polymorphism.sp)。

- **纯逻辑与立方隔离边界。** 为保持纯核心逻辑自洽，运行时箭头 `A ~> B`（以及未确定为 `Pure` 的 `A -[p]-> B`）虽然位于 `Type@<u \/ v>` 中（允许放入 `List`、`Option`、`Either` 和能力记录等容器），但遵守四条硬性隔离规则：
  1. `A ~> B` 与 `A -> B` 是互异的类型构造子，不得在逻辑内核中擦除或等同为 `A -> B`。
  2. `Id.funext`、`Path.funext`、`Id.pointwise`、`Path.pointwise` 与[函数 η 归约](conformance/cases/static/accept/purity-eta.sp)仅适用于纯箭头 `A -> B`，不适用于[运行时箭头](conformance/cases/static/reject/purity-eta-runtime.sp)或[纯度尚未确定的箭头](conformance/cases/static/reject/purity-eta-variable.sp)。见[禁止对运行时函数应用 funext](conformance/cases/static/reject/purity-funext-runtime.sp)。
  3. 类型计算、定义相等、静态证明、`when` 精化条件、`static` 初值、`property` 定义体、`as type`／`as fn` 解释体及纯函数 `->` 正文中一律禁止调用非 `Pure` 箭头（见[纯函数中拒绝运行时调用](conformance/cases/static/reject/purity-runtime-in-pure.sp)）。运行时函数体不做纯定义归约。
  4. 立方结构只作用于 Kan 类型，见 [S-path](#s-path)。含 `A ~> B`、未确定为 `Pure` 的 `A -[p]-> B`、`Ref`、`ByteBuffer` 或 `HostHandle` 的类型不是 Kan 类型，不能作 `Path` 或维度类型的载体，也不参与 `coe`、`hcom`。同一类型 `Id` 及其消去对这些类型照常成立。
- **稳定局部结果与运行时原语。** 在 `~>` 正文中，带运行时计算的实参或调用结果须先按从左到右求值一次，以稳定的局部变量进入后续依赖类型或精化证据，禁止重复求值或让局部索引逸出作用域。原语 `builtin.Ref` 的 `new`、`get`、`set` 均要求 `Runtime`（`~>`）；[平台模块](#d-platform)可以把外部操作包装为普通函数或能力记录。

#### S-byte-buffer

[核心契约](contracts/builtin.sp)的 `builtin.ByteBuffer: Type@<0>` 表示固定长度的可变字节缓冲区。按 [S-primitive](#s-primitive) 核对声明身份，不能用[记录构造](conformance/cases/static/reject/byte-buffer-forged.sp)创建。与 `Ref` 一样，缓冲区不满足 [Kan 条件](#s-path)。可以构造同一缓冲区的 `Id` 自反证明，不能将它用作[`Path` 的载体](conformance/cases/static/reject/byte-buffer-path.sp)。

`new`、`length`、`write`、`snapshot` 及各字节序的定宽整数／浮点读写方法都要求 `~>`。可以[保存函数值](conformance/cases/static/accept/byte-buffer.sp)，即使只查询长度，也不能在纯定义或[证明的类型](conformance/cases/static/reject/byte-buffer-proof.sp)中调用。运行时调用不参与定义归约。求值后保存的局部结果按 [S-purity](#s-purity) 使用。

`write` 接受 `List[Byte]`（即 `List[numeric.U8]`），`write_u8`、`write_u16_*`、`write_u32_*`、`write_u64_*`、`write_f32_*`、`write_f64_*` 分别接受对应强类型机器值，不再接受裸 `List[Int]` 或需要运行时校验数值范围。偏移与 `new`/`snapshot` 的长度仍接受任意 `Int`，`new` 与各类读取及 `snapshot` 返回 `Option`，范围或分配失败由 [D-byte-buffer](#d-byte-buffer) 处理。只有不可变字节序列快照可按 [S-platform](#s-platform) 通过字节通道。

#### S-termination

纯全箭头 `A -> B`（`Pure`）必须可证终止。`Runtime`（`~>`）允许未证终止的递归、宿主副作用与运行时可变状态，但仍须遵守 [S-safety](#s-safety)，不能用陷阱、异常或任意结果代替发散。

1. 展开默认解释、方法、属性、视图转换和隐式调用，按实际调用依赖划分相互递归组。取得闭包与调用分开计算。函数参数和外部调用使用已知契约，组内递归边不能以自身声明为终止证据。
2. 对归纳数据跟踪严格子结构与非增关系。例如匹配 `Nat.Succ` 后的 `previous`、列表尾部、良基树的直接子树。组合递归边上的关系，每条无限调用路径都须有无限严格下降的参数链。可用大小变化分析检查闭包中每个幂等自环具有严格下降的对角项。仅在环上某处找到一次减小不足以通过。
3. 自动检查不足时，`decreases m` 给出纯全度量，默认采用自然数的严格小于及元组的字典序。对每条组内调用，在该分支的上下文中证明新度量严格小于原度量。一般关系还须提供良基证据。显式度量无法验证时报错，不能用 `~>` 绕过显式 `decreases` 检验。证明搜索超时不构成证据。
4. 未获证的递归或调用 `~>` 函数均引入 `Runtime` 纯度。组合调用纯度时不能因本地递归已通过而消去外围的 `Runtime`。在要求 `Pure` 的上下文中拒绝，允许推断时保守保留 `Runtime`。运行步数、一次实际执行结果和尾递归优化均不能改变判断。

[递归分支直接返回调用结果](conformance/cases/static/accept/recursive-index-suspended-argument.sp)时，`even(tail)` 虽然没有出现在返回类型中，仍须检查该实参及整次调用的下降关系。原样传递的回调和依赖参数只能提供非增关系。[返回 `Id` 的递归证明](conformance/cases/static/accept/recursive-id-reordered-inputs.sp)还须分别检查两个端点，即使[只有右端点改变](conformance/cases/static/reject/recursive-id-wrong-right.sp)。

[组合新的回调](conformance/cases/static/accept/recursive-dependent-composition.sp)时，调用新回调与沿列表尾递归是两种不同的调用。前者可以调用自己保存的纯函数，包括[从隐式参数组捕获的类型族](conformance/cases/static/accept/recursive-dependent-pullback-telescope.sp)。这种下降只连接闭包和它实际保存的值。重算字段或新建闭包本身不能证明递归下降。

[递归调用嵌在另一项实参中](conformance/cases/static/accept/recursive-return-inline.sp)时，仍须在该调用处验证下降。把结果绑定到局部变量后再引用多次，仍只有一次递归调用。即使最终表达式没有引用某个绑定，[该绑定的初始值](conformance/cases/static/reject/recursive-return-unused.sp)也须通过赋型。

#### S-task

[`task { ... }` 与 `await`](syntax.md#g-task) 是面向标准模块 `task.Task` 的表层语法糖，不引入新的语言内核原语、有栈协程或续延类型。

- **作用域边界。** `await` 只能直接出现在所属 `task { ... }` 块的可执行表达式中；在块外使用（见[块外 await](conformance/cases/static/reject/await-outside-task.sp)）一律静态拒绝。`await` 不得跨越[闭包 lambda](conformance/cases/static/reject/await-across-lambda.sp)、嵌套 `fn`／`method`／`static`／`type` 声明、类型注解、`when` 精化条件、匹配臂守卫或 `decreases` 度量边界。具名条件的[主语可以暂停](conformance/cases/static/accept/await-in-named-condition.sp)，证据只引用 `bind` 保存的结果。嵌套 `task { ... }` 块内的 `await` 归属于内层块。
- **从左到右展开。** 通过边界检查后，按同一期望协议 `(Req, Reply)` 将 `task { ... }` 内的表达式从左到右展开为普通 `task.Task.bind` 与 `task.Task.done` 调用（类似 ANF 提升）：
  - `let x = await t; rest` 展开为 `task.Task.bind(t, x => <rest>)`；`await t; rest` 展开为 `task.Task.bind(t, _ => <rest>)`。
  - 复合表达式中的多个 `await`（如 `await a + await b`、`f(await a, await b)`）按源码从左到右依次绑定新鲜局部变量后再求值原表达式。
  - 块尾的 `await t` 直接展开为 `t`，普通末尾表达式 `e` 展开为 `task.Task.done(e)`；`if`／`match` 各臂按分支内展开，避免提前求值未进入分支中的任务。[元组主语中的 `await`](conformance/cases/dynamic/ok/task-tuple-order.sp) 按构造顺序全部展开在选择匹配臂之前；匹配失败不重复提交。
- **纯度与良基性。** 展开后的结果仍是普通纯表达式；若块内所有表达式均为纯计算，整个 `task { ... }` 具有纯箭头 `->`，可参与静态分析、模拟与证明。`Task[Req, Reply, A]` 是良基归纳类型（[层级](conformance/cases/static/accept/runtime-universes.sp)为 `Type@<u \/ v \/ (w + 1)>`），不允许在纯函数中构造[无限递归任务](conformance/cases/static/reject/task-infinite-pure.sp)；长期无界交互程序须改为纯状态机 `task.Machine` 配合 `~>` 驱动 `task.run_machine`。
- **结构化清理与并发契约。** `task.Cleanup[Req, Reply]` 与 `task.Task` 在类型层分离，仅包含 `Done` 与 `Step`，不允许并发竞争或取消。`Task.Bracket` 将原子获取请求 `acquire`、使用体 `use`、不可中断清理 `release` 与外层续接 `next` 打包为单个构造节点；`Task.bind` 只延展 `Bracket`、`Race` 与 `All` 的 `next` 字段，静态保证清理与败者取消作用域不会被后续 `bind` 延后。参见[基础任务组合](conformance/cases/static/accept/task-basic.sp)。
- **同一任务树使用一个协议。** 在同一平台内，将要组合的各项服务表示为共同请求类型 `Req` 的不同分支，由 `Reply(q)` 选择各自的应答类型。使用同一对 `(Req, Reply)` 才能直接 `bind`、`race` 或 `all`。`race` 的结果可区分两种类型，`all` 还要求各项产生相同的结果类型。见[共用协议](conformance/cases/dynamic/ok/task-shared-protocol.sp)与[混合协议拒绝](conformance/cases/static/reject/task-mixed-protocols.sp)。
- **单请求续接。** `Task.request_then[R, P, X](q, k)` 直接构造 `Suspend`，其中 `k: P(q) -> Task[R, P, X]`。应答与结果的宇宙层级彼此独立。`Task.request` 用 `Task.done` 作续接。`bind`、`map` 及按 `bind` 展开的 `await` 仍要求输入与输出的结果类型同层。见[返回高一层的计划](conformance/cases/dynamic/ok/task-request-then.sp)和[普通跨层组合拒绝](conformance/cases/static/reject/task-cross-bind.sp)。
- **凭证与应答。** `task.Ticket` 公开原请求和 `same`，身份字段私有。用户代码不能[从整数构造凭证](conformance/cases/static/reject/task-forged-ticket.sp)。`task.Completed.reply` 必须具有 `Reply(ticket.request)` 类型。[错误应答](conformance/cases/static/reject/task-wrong-index.sp)在提交前就会被拒绝。

连续读取可以由[普通库示例](conformance/cases/dynamic/ok/task-stream.sp)表示。一次拉取从显式状态纯构造一个有限任务，结果为结束或元素与后继状态。对自然数归纳可限制拉取次数。[在构造时执行运行时操作](conformance/cases/static/reject/stream-eager-pull.sp)仍违反 [S-purity](#s-purity)。这套表示不增加语法、任务构造器或原语。

#### S-interpretation

语言只为指定位置补全操作。类型位置需要类型，直接调用位置需要函数，[裸条件](#s-default-match)需要模式。主语的静态视图和位置共同确定至多一条规则。每处省略单独展开一次，不能为同一处省略继续查询其他解释。规则不接受外部登记、局部替换或由期望结果选择的候选。例如 `policy` 的类型声明了 `as fn = apply;`，且调用结果为 `Bool`，那么 `if policy(s) { a } else { b }` 有两处省略。调用展开为 `policy.apply(s)`，条件补上 `Bool.True {}` 模式。

在类型或分支 S 的直接正文中，[`as type` 或 `as fn`](syntax.md#g-interpretation) 定义普通依赖函数 `(r: S) -> T(r)`。r 是内部的新鲜绑定。字段与分支收集完毕后，在声明处的词法作用域、层级、参数和索引下检查注解与定义体，两处都可直接引用[实例成员](#s-receiver-scope)，并以 `self` 引用 r。

关键字指定使用位置。每个类型或分支在自己的正文中每类至多声明一条。即使省略注解、注解仍待归约，或两条规则的层级、参数组和签名不同，同类声明也在重复声明处报歧义。

| 声明 | T 按定义归约后的外层构造 | 启用位置 | 展开例子 |
| --- | --- | --- | --- |
| `as type = Obj;` | 宇宙 `Type@<u>` | 要求一个类型的位置，包括注解和已知要求宇宙的实参 | `x: c`、`List[c]` 分别按 `x: c.Obj`、`List[c.Obj]` 检查 |
| `as fn = apply;` | 函数类型，含依赖函数和显式或隐式参数组 | 应用中直接被调用的项 | `f(x)` 按 `f.apply(x)` 检查 |

有注解时检查 T 良构，再按 T 检查 e。例如 `as type: Type@<u> = Obj;` 限定载体层级，`as fn: Int -> Int = x => x + 1;` 为 lambda 提供参数类型。省略注解时在声明处推断 e 的类型作为 T，不能靠使用处的调用或实参求解。`as fn = x => x;` 缺少确定参数类型的依据时须拒绝。省略的宇宙层级按 [S-universe](#s-universe) 推断。

两种写法都须核验 T 与指定位置相符。透明别名可以按定义展开。`as type = Int -> Int;` 的结果是一个类型，`as fn: Int -> Int = x => x;` 的结果是函数。`as type: Int = 42;`、`as fn: Type = Int;` 以及对任意 `A: Type` 声明的 `as type: A = value;` 都须拒绝，不能等实例化后才确定类别。声明不串联解释来满足目标。

每条规则都须独立核验类型、纯性和全定义性，含传递调用。即使从未使用，也拒绝循环论证、未解目标和未满足前置条件的计算。例如[通过方法调用自身](conformance/cases/static/reject/interpretation-recursive.sp)会循环使用正在检查的规则。

规则随 S 可见，不引入名字、构造参数、独立的相等分量或 `<:` 关系。公开解释须保持[当前视图的相等](#s-equality)，比较依赖目标时，先沿相应的同一性证据或路径运输。类型中的计算仍须满足纯性和终止要求。

1. 先检查原项 s，展开其静态类型 S 的透明别名。原项已经是类型或函数时，在对应位置直接使用。层级或调用参数不合要求时按普通规则报错，不重试解释。
2. 只取 S 直接声明的对应类别，不沿父类型、成员或精化投影寻找解释。代入层级、实参和接收者后检查结果。函数位置先确定签名，再检查调用实参。不得试调用、比较结果类型或根据声明顺序选择规则。
3. 解释与同一源、同一目标的已核验[子类型转换](#s-relation-completeness)冲突时，在使用处报错。没有对应解释时沿用普通检查规则。选定的解释只展开为该依赖函数的一次应用，禁止串联解释或借助子类型转换及精化引入凑出目标。

当上下文已确定需要一个类型时，可以展开类型解释。例如在 `Refined[Schema, s => s]` 中，族的结果位置要求一个类型，可以使用 `Schema` 为 s 声明的类型解释。仅有待解的 `?A` 时保留原项，不枚举解释推断泛型实参或公共类型。`let t = s;` 和 `id(s)` 都保留原结构。

仅知道期望类型是函数类型，不会触发函数解释。给定上表的 f，传递函数值要写 `map(f.apply, xs)`，不能靠 `map(f, xs)` 自动取出操作。成员查找、构造器、模式、默认匹配、相等载体和普通值转换均不搜索解释。

### 数据构造与模式匹配

#### S-field-unique

同一类型的 `field`、`property` 和 `method` 共用实例名字域。同一正文不能用多个声明定义同一实例名字，即使一个是 field、另一个恰好能实现它。只有继承来的独立 field 可以按 [S-member-specialization](#s-member-specialization) 特化。

实例成员与[容器侧绑定](#s-static-unique)分属两个名字域，可以[同名](conformance/cases/dynamic/ok/member-namespaces.sp)。`property` 和 `method` 展开为带接收者的函数，不引入或占用容器侧的名字。`x.f()` 不会自动转成 `T.f(x)`，反向也不成立。要让两种写法调用同一实现，须显式转发。

#### S-receiver-scope

类型或分支在自己的声明中保留其名字。实例成员（含继承成员）、参数和局部绑定均不得遮蔽该名。例如 `type T { field n: Int; cases { n; } }` 中，分支 `n` 继承的字段会遮蔽分支自己的名字，因此仍须拒绝。当前容器侧的值、函数和具名重载集必须用类型项限定，如 `Mapper.op`。同名的 `field op` 和 `static op` 分属两个名字域，分别用 `op` 和 `Mapper.op` 读取。

在字段类型、派生成员、`as type` 和 `as fn` 中，[裸名](conformance/cases/dynamic/ok/receiver-name-order.sp)先查声明内部的词法绑定，再查当前实例视图，最后查外层的参数和词法绑定。类型侧成员不参与这个查找。所有表达式和注解都按绑定身份解析，局部 lambda、模式及 `let` 保持词法作用域。不根据期望类型或后续选择器重新选取名字。字段类型仍受依赖规则限制，字段默认值、默认模式的构造头、类型侧 `static` 和 `fn` 不能隐式访问实例。

实例派生计算一律为当前实例引入 `self`：`method` 的签名和定义体、`property` 的类型和定义体，以及 `as type`、`as fn` 的注解和定义体。嵌套闭包可以捕获它。因此 `method f(x: A) -> B { b }` 与对应的函数值 `property` 在接收者绑定上完全等价，归纳类型也能用 [`match self`](conformance/cases/static/accept/receiver-inductive-property.sp) 特化父类型的值字段或给出依分支变化的解释。字段默认值、`as super`、`refines`、默认模式 `match P;` 以及类型侧 `static`／`fn` 不绑定 `self`。[例子](conformance/cases/static/accept/receiver-bindings.sp)中的 `self.op(op(x))` 先调用形参，再调用字段。其他声明中若局部名字遮蔽了要访问的成员，须给局部绑定换名。`Self` 仍按 [S-open-self](#s-open-self) 检查。显式的词法绑定和[后缀 `when`](#s-refinement) 引入的 `self` 各有自己的作用域；后缀 `when` 的 `self` 遮蔽接收者，需要同时引用接收者时先在定义体中用 `let` 保存。

#### S-case-ctor

直接正文没有 `cases` 的普通类型或分支提供记录构造形式 `T { fields }`。原语类型使用登记的引入规则，见 [S-primitive](#s-primitive)。构造实参只对应当前视图仍独立的 field。必填项须齐全，不能重复，不能额外给出 property 或 method，即使给出的值与定义相同。按依赖顺序检查各项的类型，已特化的成员使用其定义。基础子集尚不含默认值；扩展中的默认值按 S-member-defaults 检查。空记录写 `T {}`；`T` 单独出现是类型项，不是 T 的数据实例。

正文显式列出 `cases` 时没有额外的本体构造器，实例必须来自已声明分支。即使只有一个分支，也不自动选择它。`type Never { cases {} }` 没有值；`type EmptyRecord;` 与 `type EmptyRecord {}` 是可构造的空记录。带公共字段的空 `cases` 也不会退化成记录。

#### S-inductive

`cases { ... }` 只能直接属于类型或分支的正文，组内每项都声明一个新分支。每个直接分支 `T.C` 都获得到 T 的分支注入并继承公共实例要求。分组之外的嵌套 `type`只组织名字，不自动建立这种关系，也不计入分支集合。

`cases` 是透明分组，不引入绑定、可见性或新的词法作用域；分支直接进入所属类型的容器侧名字域。每个类型或分支的直接正文至多有一个 `cases` 块，重复块即使为空也拒绝；分支名字不能重复，也不能与组外的辅助类型或其他容器侧绑定重名。分支不接受 `pub` 修饰符，直接继承所属类型的可见性。

在每个固定的参数／索引实例下，归纳类型由所有可适用分支覆盖且分支互斥。分支没有 cases 时是普通记录分支，有 cases 时是嵌套归纳分支；只有前者具有直接记录构造形式。每个值在同一归纳根下有唯一的分支归属，不能通过新增外部关系让它同时落入两个兄弟分支。

归纳子根的全部分支须被父根覆盖。覆盖检查依据已建立的关系与索引，不按分支名称或数量判断，也不自动复制分支命名空间。`cases` 中的 `C;` 引入新分支。要声明它的父类型，须在这个分支的定义头写 `C <: Existing;` 或等价的 `where` 判断。

分支子类型可以增加字段和要求；父分支匹配接纳其子类型，向上使用不修改源值。匹配只提供当前分支视图的成员，不恢复隐藏的具体子类型。相等和重建采用[同一组分支与独立字段](#s-equality)。公共字段经多条路径到达同一要求时只保留一份一致解释，不生成重复成员。分支可被多个归纳根通过已核验关系接纳，但同一根内不得重叠；不能以先匹配哪个分支解决冲突。

递归数据必须严格正。先展开透明别名，收集独立字段（包括私有和擦除字段）、继承的存储要求和各分支的类型依赖，按相互可达性划分递归组。逐一核验回到该组的每条路径，包括经分支或另一声明返回的路径。

- 元组、依赖对、记录的独立字段与函数结果允许严格正出现。进入任何函数输入后，路径上不再允许出现本组的类型。再经过一个输入也不能恢复资格。[双重逆变](conformance/cases/static/reject/positivity-double-negative.sp) 因而失败。
- 经类型构造子的实参嵌套时，沿相应形参对独立字段和分支的实际使用传递约束，互相依赖的形参共同检查到约束稳定。例如 [List 中的子树](conformance/cases/static/accept/positivity-tree.sp) 合法。对含可变读写的 `Ref` 或不透明类型函数等不能证明严格正的位置，拒绝其中的递归出现。标注 `+A` 只规定[变型](#s-variance)，不能充当正性证明。
- `type Bad { field run: Bad -> Empty; }` 可以将自身传给自己的字段，绕过函数调用图得到空类型的闭项。拒绝在类型形成时生效，即使尚未调用该字段。方法和派生定义的计算依赖另按 [S-termination](#s-termination) 检查。

这里不额外引入通用归纳原理或构造器重建等式。

#### S-match

`match e { T.C { ... } => e_c, ... }` 从 e 的静态类型确定合法模式，并要求穷尽。对带 cases 的类型 T，依据该视图公开的完整分支集合检查，包括索引排除的不可能情况及公开的嵌套分支。普通记录可解构自身视图中的独立 field。可显式匹配 `e.p` 的结果，但记录模式不能把 property 或 method 当作构造字段。仅有 `S <: T` 不能把 S 当作 T 的可测试分支，即使有兜底也拒绝。模式只能点名当前视图中在此处可见的字段。各臂按同一结果族 `R` 检查，主语为 s 时整个匹配的类型为 `R(s)`。仅当结果族为常量时，各臂直接按同一固定类型检查。

普通解构 `let P = e; body` 按单臂 `match e { P => body }` 检查和执行。若有注解，先在所给类型下检查 e，再用该静态视图匹配。P 必须覆盖所有可能输入，允许按索引和 [S-refinement-coverage](#s-refinement-coverage) 排除不可能分支。仍有缺口时静态拒绝，无隐式失败或额外运行时断言。例如 [Both 的解构](conformance/cases/dynamic/ok/let-covered.sp) 依赖两个分量的证据，[只有左边成立](conformance/cases/static/reject/let-partial-tuple.sp) 不足以通过。成功后模式绑定只在余下块中可见。

主语在各臂之外形成，按源码顺序选择第一条成功的匹配臂。模式可以重叠，重叠臂的结果不要求相等；兄弟分支的类型互斥与匹配臂的重叠是不同判断。兜底只覆盖剩余输入，不扩大合法模式范围。完全不可达臂的诊断政策仍见待定设计。

`P when C => e` 在 P 的成功环境中按匿名 [S-if](#s-if) 检查 C，在 C 的成功环境中检查 e。模式及守卫中新引入的名字不能重复，只作用于本臂后续部分。守卫的纯度计入整个匹配，所有臂均须通过静态检查。检查穷尽时仅使用不带守卫的臂，照常排除不可能输入。即使条件恒真或看似互补，也[不能单靠守卫补齐覆盖](conformance/cases/static/reject/guard-only.sp)。无条件臂可以分别覆盖各构造子，不必使用通配符。

成功分支可以使用[保存的纯递归结果](conformance/cases/static/accept/match-saved-recursive-result.sp)及其已测试字段。通过[可展开的包装函数](conformance/cases/static/accept/match-transparent-recursive-result.sp)得到同一主语时，这些等式仍然成立。[另一次以不同参数发起的调用](conformance/cases/static/reject/match-saved-recursive-other.sp)不能据此获得相同字段。嵌套守卫失败后，回退分支只保留进入该守卫前已成立的事实。例如[外层守卫](conformance/cases/static/accept/match-recursive-guard-fields.sp)给出 `tail`，内层守卫的失败不会把 `trim(tail)` 精化为 `Empty`，因此兜底臂不能[直接用 `0` 代替 `first(trim(tail))`](conformance/cases/static/reject/match-recursive-guard-fallback.sp)。运行时主语仍按 [S-condition-evidence](#s-condition-evidence) 使用本次保存的结果。

模式中的新绑定逐处写 `let name`，如 `T.C { value: let x }`、`(let left, let right)`。绑定只在成功分支可见。构造头引用已有类型，`_` 不绑定。对 MLTT 归纳类型，若整个匹配在动机 `C(s)` 下检查，构造子分支按该分支的值 `c` 检查为 `C(c)`，字段可依赖前面的字段。空分支集合容许空匹配消去到期望类型。[MLTT 基础](#s-builtin-mltt)

对原语整数字面量匹配，若整个匹配在动机 `C(s)` 下检查，字面量分支 `k` 按 `C(k)` 检查。残余 `_` 分支由内核原语字面量消去保证主语不等于已列字面量，对每个已列的 k，证据类型 `when (k = s)` 在该分支归约为 `builtin.Empty`。

字段类型按声明顺序实例化，子模式按书写顺序检查。先把字段类型中对前面字段的引用换成同一主语的投影。每个测试成功后，后续子模式、守卫和正文都可用这个等式归约类型。若 `value: F(tag)`，且 `F(true)` 归约为 `Int`，则 [先匹配 `tag` 再测试 `value: 7`](conformance/cases/dynamic/ok/eliminate-record-index.sp) 合法。[反过来测试](conformance/cases/static/reject/eliminate-record-reverse.sp) 时还不能使用该等式。`value: let v` 只引入绑定，可以先保留 `v: F(p.tag)`，再在正文中利用后续测试。上述等式不转给[另一个主语](conformance/cases/static/reject/eliminate-record-foreign.sp)或[守卫失败后的下一臂](conformance/cases/static/reject/eliminate-record-guard.sp)。

检查动机时按声明顺序重建完整主语。跳过的字段仍由原投影给出。即便两个字段具有同一类型，也要保留[原来的参数位置](conformance/cases/static/reject/eliminate-tuple-permuted.sp)，包括[同一等式的两个证明](conformance/cases/static/reject/eliminate-proof-other.sp)。[返回族自身的匹配](conformance/cases/static/accept/eliminate-case-result.sp)按同一主语的分支归约。若[标签带有类型字段](conformance/cases/static/accept/eliminate-case-tag-family.sp)，在 `kind: From { T, sample }` 分支中，`value: Elem(kind)` 可以归约为 `value: T`。这条等式允许 `sample` 和 `value` 作为同型实参使用，但[交换两者](conformance/cases/static/reject/eliminate-case-tag-family-other.sp)还要重新检查依赖整个输入的返回类型。

结果类型可以同时依赖主语和多个投影。例如在 [`C(p, p.kind, p.value)`](conformance/cases/static/accept/eliminate-case-tag-motive.sp) 中，`p.kind` 表示包括全部载荷在内的标签。即使第一个参数仍构造同一个 `p`，后两个参数也要[逐一对应](conformance/cases/static/reject/eliminate-case-tag-motive-other.sp)。

遇到直接声明 `as super` 或 `refines` 的记录时先按 [S-refinement-pattern](#s-refinement-pattern) 展开，再做通常的模式合法性和覆盖检查。在第 i 臂可使用当前模式成功的证据和先前无守卫臂的模式失败反证。它们来自实际选择该臂的有序匹配，见 [S-condition-evidence](#s-condition-evidence)。

#### S-default-match

在类型或分支的原正文中，[`match P;`](syntax.md#g-default-match) 为当前静态视图的裸条件指定一个模式。每个视图至多有一个有效模式。声明随类型可见，不引入名字，不接受单独的可见性标记、外部登记或局部替换。无论是否使用，都在声明处检查。

1. 收集字段和分支后，在声明的词法环境、层级、参数和索引下按 [S-match](#s-match) 检查 P。整个模式匹配当前实例。可以嵌套观察公开分支和独立字段，遵守 [S-view-elimination](#s-view-elimination) 和[基础模式](#s-refinement-pattern)的限制。任何深度都禁止 `let`。要提取值或证据须在使用处写显式模式。
2. 每个记录构造头须静态解析到一个固定的合法构造声明。允许分组、限定名、层级实参和族应用，方括号中的实参限于同样的静态名字路径或数字字面量。例如 [`Decision[P].Yes`](conformance/cases/static/accept/default-match-generic.sp) 在所有合法 P 下都指向同一分支。透明别名保留声明身份。参数可以作为族实参，但[参数本身不能充当构造头](conformance/cases/static/reject/default-match-parameter-head.sp)。不得读取实例来选择构造头或实参，也不能通过调用、条件、运算或位置解释计算构造头。仅有纯性和终止证明不足以允许[计算型构造头](conformance/cases/static/reject/default-match-computed-head.sp)。这些限制只针对默认模式。
3. 归纳根声明的模式在声明处沿词法上的 `cases` 逐层特化，包括[嵌套分支](conformance/cases/dynamic/ok/default-match-family.sp)。任何已获得模式的分支都不得[重复声明或覆盖](conformance/cases/static/reject/default-match-override.sp)，即使模式相同。上层没有指定模式时，分支可以声明自己的模式，作用范围仅含该分支和它的词法子分支。普通嵌套 `type`、额外的子类型关系、`as super` 和 `refines` 不传播默认模式。
4. 对每个分支注入 `ι: C -> T`，先代入 [S-index](#s-index) 核验的所属实例，再将 T 的模式限制到 C。例如在[带索引的 Expr](conformance/cases/static/accept/default-match-indexed.sp) 中，数字分支仍要检查字段 n，布尔分支直接失败。对任意 `x: C`，特化的成功条件与在 T 下用原模式匹配 `ι(x)` 一致。排除不相交的标签，已知命中的标签仍须检查剩余字段模式。若标签和索引已决定成败且没有剩余测试，直接取对应结果。不能因某个中性字段或开放索引尚不能判定就选择失败。保留原绑定身份与依赖结果族，不在 C 下重新解析兄弟分支名，也不把任意子类型当成可测试分支。

元组的默认模式按分量的静态视图递归组成。每一项都须有唯一的默认模式。依赖对的后项类型可引用已保存的前项投影。为后项选取模式时，可使用前项测试成功时的等式。例如在[依赖对的默认模式](conformance/cases/dynamic/ok/eliminate-default-tag.sp)中，命中 `Mode[A].On` 后，`F(p.0)` 归约为 `Bool`，于是 `p.1` 使用布尔默认模式。此时[另一个依赖对](conformance/cases/static/reject/eliminate-default-tag-other.sp)的 `F(q.0)` 仍然未知。构造表达式不引入模式绑定。零元组 `builtin.Unit` 的空模式恒成功，单元元组保留一层产品。透明别名和已保存的元组值使用同一规则。例如 `(: Bool, : Bool)` 的默认模式是 `(Bool.True {}, Bool.True {})`。普通记录仍须声明自己的模式，空记录也不借用 `Unit` 的规则。

裸条件先确定主语的静态类型，展开透明别名，只使用该视图已确定的有效模式。类型未知或没有模式时拒绝，不搜索父类型、隐藏子类型、同名构造器或转换函数。显式模式按普通规则检查。对业务判定可显式调用[具名谓词](conformance/cases/dynamic/ok/named-access-condition.sp)，或传入策略函数。

标准库只在 `Bool` 根声明 `match Bool.True {};`。预加载的布尔字面量是可遮蔽的透明定义，在 `Bool` 下有 `true ≡ Bool.True {}` 和 `false ≡ Bool.False {}`。根模式在 `Bool.True` 下恒成功，在 `Bool.False` 下恒失败。其他归纳类型遵守同一规则。裸条件不会自动调用判定器，`x ~= y` 与 `x ~~ y` 分别形成 Id 与 Path 类型，两者都不提供布尔判定。`==` 和其他普通中缀表达式按结果类型取得模式。

#### S-if

`if C { a } else { b }` 展开为普通匹配。显式条件 `P = e` 直接产生 `match e { P => a, _ => b }`，不查询 e 的默认模式。带臂的完整 `match` 也始终观察原主语。裸条件 `e` 按 [S-default-match](#s-default-match) 补全模式 P，与显式条件使用相同的主语、作用域与求值顺序。普通 `if`、具名 `if h:` 和 [`when`](#s-refinement) 共用同一次模式特化与条件展开。

例如 `Status` 声明 `match Status { code: 0 };` 时，`if read_status() { a } else { b }` 展开为以下匹配。

```text
match read_status() { Status { code: 0 } => a, _ => b }
```

按 [S-safety](#s-safety) 检查两臂后才能消去已知的条件分支。即使某一臂不会执行，其中[未证除数非零的除法](conformance/cases/static/reject/default-match-partial.sp)也须拒绝。

若分支特化已确定结果，仍以新鲜局部变量绑定原主语一次，再进入选中的分支。进入类型的纯全计算可按普通绑定归约。[泛型分支证据](conformance/cases/static/accept/default-match-case-evidence.sp)中，`when (d)` 在 `Decision[P].Yes` 下归约为 `Unit`，在 `Decision[P].No` 下归约为 `Empty`。带字段测试的模式保留需要的消去。

`if C1, C2` 与 `if (C1, C2)` 都展开为 `match (e1, e2) { (P1, P2) => a, _ => b }`。每项可显式写 `P = e` 或按静态视图补出模式，保留嵌套层次。所有分量主语都在原词法环境中检查，不能使用本次匹配引入的绑定、证据或索引精化。同名引用仍指向[外层变量](conformance/cases/static/accept/condition-outer-subject.sp)。只有整个模式成功，才在成功环境中检查 a。需要前项证据时写[嵌套条件](conformance/cases/dynamic/ok/tuple-dependent.sp)，需要模式绑定时也可写[匹配守卫](conformance/cases/dynamic/ok/conditional-bindings.sp)。

失败时在匹配之前的环境中检查公共 b，并按 [S-condition-evidence](#s-condition-evidence) 提供可形成类型的整体反证。`else if` 在该失败环境中开始新的匹配。最终 `else` 必需，结果类型、覆盖及依赖消去均服从展开后的普通匹配规则。

普通 `if` 与具名 `if h:` 共享同一个依赖结果族。若 `b: Bool` 且 `R(b)` 在真分支归约为 `Int`、假分支归约为 `Unit`，那么 `if b { 1 } else { () }` 与 `if h: b { 1 } else { () }` 都按 `R(b)` 检查。具名形式额外绑定本次匹配的证据。[对照案例](conformance/cases/static/accept/conditional-dependent-result.sp)

#### S-view-elimination

当前视图的所有观察与消去必须保持该视图下的相等。`S <: T` 本身不授予通过 T 测试 S 的运行时身份、恢复隐藏字段或调用隐藏成员的能力；类型内部、辅助函数和透明别名也不能绕过此边界。归纳根可观察其公开分支，不能进一步测试分支下未公开的具体子类型。没有 field 的普通 Open 不能区分其空子类型 A/B；将匹配结果包成 Bool 或补上兜底都不使这种测试合法。

模式的相容性同时约束是否成功和成功后暴露的绑定数据，不能只保证标签测试稳定却返回带隐藏字段的子类型值。通过当前可见字段计算谓词、构造带证据的精化值仍然合法；这不恢复原来的名义实现身份。需要观察额外标签时，必须在取得父视图之前显式保留它，并在携带该标签的类型下比较。当前规则不提供表示层测试及证明式提升的额外入口。

#### S-record-field

对记录值或已知分支构造项选择字段时，字段必须属于该接收者的实例契约。找不到实例成员时，不转向其类型项查找，也不生成类型侧的字段投影函数。完整的成员查找边界见 S-member-lookup。

#### S-nested-ctor

嵌套的归纳分支没有本体构造器，其值通过内部 cases 的普通分支构造。路径累计公共字段；独立辅助类型不产生分支注入，也不继承外层的实例字段。

#### S-sibling-path

不能沿兄弟分支拼接路径。

#### S-path-shadow

嵌套路径上的字段不得遮蔽已累计的公共字段。分支可以按 [S-member-specialization](#s-member-specialization) 实现公共 field，保留该要求的身份与类型约束，不另建同名字段。

### 成员与类型项

#### S-member-lookup

`e.member` 只查接收者 e 在当前静态视图中可见的成员。找不到成员时，不能换成类型项或另一个父类型项继续查找。实例上的三种声明都能用点号选取。

| 声明 | 选择 `e.member` 的结果 | 独立构造与重建 |
| --- | --- | --- |
| `field x: T;` 或 `field x: T = d;` | 投影当前实例的 x，函数值不额外绑定 self | 是，默认值只允许省略实参 |
| `property x: T = b;` | 在接收者上求 b，直接使用成员名 | 否 |
| `method f(x: A) -> B { b }` | 以接收者为 self，得到函数 `(x: A) => { b }` | 否 |

`property` 和 `method` 统称派生成员。`method` 完成名字解析后按[函数绑定规则](#s-container-scope)展开为函数值 property。两者在内部都保留接收者。若 `self.stored` 是整数，读取它写成 `method read() -> Int { self.stored }`。`e.read` 取得绑定函数，`e.read()` 才调用它。零参方法不能代替要求整数的 field。

方法名后的隐式参数组进入函数类型。假设 `box: Option[A]` 是实例字段，以下两种声明各自给出同一个绑定函数。

```text
method map[B](f: A -> B) -> Option[B] { box.map(f) }
property map: [B] -> (A -> B) -> Option[B] = [B] => f => box.map(f);
```

两种声明都允许取出 `sample.map`、用 `sample.map(f)` 推断 B 或用 `sample.map[Int](f)` 补传 B。检查 property 的初值时，期望的隐式函数类型允许省略外层 `[B] =>`。[隐式参数与推断](#s-generic-inference)

派生成员可直接声明，也可特化继承的 field。两者都在定义处固定。定义在 T 上的派生成员展开为带隐式接收者的函数，签名不含 `Self` 时接收者类型是 T，继承使用时先取得 T 视图。签名使用 `Self` 时，按 [S-open-self](#s-open-self) 以 `[Self <: T](self: Self, ...)` 检查。继承保留原声明身份与词法绑定，不在子类型中重新解析定义体。

向上使用只提供目标契约的成员。父类型自己定义的派生成员使用父定义。若父类型声明的是 field，读取的是转换时提供给该 field 的值，见 [S-relation-completeness](#s-relation-completeness)。父视图不能再找回子类型的其他成员。

例如 `c: Counter` 时，`c.next()` 选取实例成员并绑定 c，`Counter.next(c)` 选取容器侧的函数并显式传入 c。两个名字独立解析。即使成员[不可见](conformance/cases/static/reject/member-visibility-no-retry.sp)、[不可调用](conformance/cases/static/reject/member-call-no-retry.sp)或实参不匹配，也不换域重试。

类型项本身也是项。`Nat.additive` 查找 Nat 正文中的容器侧绑定，`Nat.additive.op` 和 `m: Monoid` 时的 `m.op` 查找结构值的实例成员。二者都不会给 `Nat` 或 `n: Nat` 添加 op。成员是否可用取决于接收者的契约，名字的大小写不影响查找。

#### S-associated-function

关联函数由所属类型或分支在自己的正文中以 `fn f` 声明。其身份由包、模块、容器路径和 f 确定，调用写作 `T.f(args)`。普通类型和原语类型共用这条规则。模块与类型先收集同一作用域的声明头，再核验签名和定义体，因此签名可引用后写的同级类型，函数可按终止规则递归。

族级函数自行绑定所用层级和参数，可在整个族上选取。例如 `List.induct[A](C, empty, item, xs)` 的 A 是归纳器的隐式参数。成员的签名或实现若依赖外层类型实参（含经其他成员产生的依赖），选取它时须确定这些实参，如 `Box[Int].make`。容器侧函数只在原声明的作用域中完成定义。语法拒绝后写的 `fn T.f` 声明头和带正文的归属判断。模块限定名与透明别名按原声明路径选取既有成员。

#### S-static-unique

容器侧的 `type`、分支、`module`、`static`、`fn` 和 `overload` 共享名字域，禁止同域的重复定义。待补声明与其唯一兼容定义是同一个绑定。[同名函数与重载集](conformance/cases/static/reject/overload-fn-conflict.sp)冲突。它们与 `S-field-unique` 的实例域分别查找。

#### S-static-no-inheritance

`Child <: Parent` 只建立实例侧的可替代关系，不把 Parent 的容器侧成员加入 Child。`static` 数据、函数值、`fn` 与[具名重载集](conformance/cases/static/reject/overload-not-inherited.sp)统一不继承。公设、嵌套类型和模块也不沿子类型关系复制名字。cases 建立的分支注入遵守同一边界，公共实例要求仍按 S-inductive 继承。

即使 Parent 的成员是 `pub`，缺失的 `Child.member` 也不能回退到 `Parent.member`；Child 的正文同样不能沿父类型关系补找未绑定的裸名字。普通词法作用域查找仍按定义位置进行，不沿子类型关系扩展或重新绑定。

复用必须明确来源：直接调用 `Parent.f(child)`，或在 Child 内声明 `static f = Parent.f;`、带签名的绑定或转发 fn。新绑定仍须满足自己的注解和证明义务；复用 `Parent -> Parent` 函数不自动得到 `Child -> Child`，也不改变原函数体中的名字绑定。

实例 field 和证明 field 的继承不受这条规则取消。property 和 method 只继承实例选择，不复制成子类型的容器侧 fn。派生定义中写 `Parent.step` 时始终访问 Parent 的成员；即使 Child 声明同名 static，也不重新解释成 `Child.step`。

例如已核验 `Nat <: Int` 且 Int 自己声明 neg 时，`Int.neg(n)` 可以按原签名接收自然数，结果仍由原签名决定；未自行声明 neg 的 Nat 不允许 `Nat.neg(n)`。不因为成员恰好是函数就提供另一套继承规则。

#### S-open-self

派生成员隐式绑定的 `Self` 是当前完整接收者类型，只提供类型身份，不提供本体构造器或容器侧成员。可以把它用于注解、类型实参和返回类型，方法还可以返回已有的 `self`；不能写 `Self { ... }`、`Self(...)`、`Self.step` 或 `Self.make(...)`。这不是“字段补齐即可构造”的限制：即使类型没有数据字段，也不能通过隐式 Self 构造。分组、局部别名或传递 Self 不增加这些能力。

需要构造或访问静态成员时，使用明确的类型项，如 `Counter { value: 1 }`、`Counter.make(1)`、`Counter.step`；构造结果具有该具体类型，不自动缩小为 Self。Self 已是完整接收者类型，不能再次写 `Self[B]`。继承来的派生成员仍在定义它的类型上展开。以父类型注解的接收者选择它，不恢复原始子类型。签名中的 `Self` 是有上界的接收者参数，返回已有的 self 时保留调用处的具体类型，但不能覆盖派生定义。

普通 `fn`／`static` 不引入隐式接收者或随子类型重新绑定的 `Self`。要保留实参的具体子类型，可显式写 `fn keep[T <: Counter](value: T) -> T { value }`。`Self` 的拼写仍是普通名字；显式同名参数按普通参数检查，外围隐式 Self 的引用仍保留上述能力限制，不能因改名或捕获而得到构造器或静态成员。

#### S-static-capture

类型（包括分支类型）中的 `static` 与 `fn` 不绑定某个实例，不能捕获该实例的数据；读取实例数据须显式传入接收者。这不禁止结果块里的函数按词法作用域引用外层已经绑定的 `self`；`fn` 与同位置的 `static` 函数值使用相同的捕获规则。

#### S-type-item-membership

每个已应用的名义类型项及分支类型项的[主类型](#s-principal-type)是由[类型形成](#s-universe)确定的宇宙。定义头 `type Z: T`、分支头 `Z: T` 或等价的 `where Z: T` 只能约束这个宇宙。T 必须在声明环境中按定义归约到适当的 `Type@<u>`。省略时推断层级，多次约束须一致。`type F[A: Type]: Type` 约束的是每个合法 A 下的 `F[A]`。不能用 `type Fin: Nat -> Type` 引入未绑定的参数。

普通记录、归纳根、分支、原语类型和应用后的类型族遵守同一规则。`type Nat: Monoid[Nat]`、`type A: Type where A: B`（B 为结构类型）及分支头 `K: Kind.Left` 都必须静态拒绝。即使目标为空记录、只有一个分支、每个字段都有默认值或[同名成员齐全](conformance/cases/static/reject/type-item-complete-structure.sp)，也不从 `static` 或 `fn` 自动构造另一份结构。实例子类型另按 [S-relation-completeness](#s-relation-completeness) 检查。

在原正文中声明普通的具名结构值，即可同时提供多种结构。每个初值独立核验必填字段、合法默认值、分支选择和证明。调用者按名字选取，既不进行全局实例搜索，也不从期望结构回推某个成员。

```spore
type Kind { cases { Left; Right; } }
type Item {
    cases {
        A { pub static kind: Kind = Kind.Left {}; }
        B { pub static kind: Kind = Kind.Right {}; }
    }
}
static a: Kind = Item.A.kind;
static b: Kind = Item.B.kind;
static value: Item = Item.A {};
```

这里 `Item.A <: Item` 说明实例可以向上使用，`Item.A.kind: Kind` 说明具名值的类型。`Item.A`、`Item` 和 `Item.A {}` 均不能直接当作 Kind 使用。

#### S-applied-family

Functor 是参数化的类型族，Functor[types, types] 是其应用得到的函子结构类型；Applicative、Selective、Monad 通过子类型关系逐步增加要求。types 是范畴结构项，其 Obj 字段为 Type，不与宇宙 Type 本身混同。

Option 的 Monad 结构描述整个一元类型族及其跨元素类型操作。族级的 `Option.monad` 独立绑定自己的参数。逐实例提供的值可以引用外围参数，例如 `F[Int].applied`，见[族与应用后的成员](conformance/cases/static/accept/membership-pointwise.sp)。`type Option[A: Type]: Monad` 的目标不是宇宙，须拒绝。`Option[Int]` 和其中的数据值均不获得 Monad 归属。

#### S-membership-assertion

独立判断 `v: C;` 只检查已有项 v 在当前上下文中可按 C 使用。它可以检查具名值、已有子类型视图或宇宙归属，不能创建名字、引入关系、提供字段或改变 v 的主类型。断言可重复，顺序不影响成员和类型。`[A: Type] F[A].applied: Descriptor[A];` 在每个合法 A 下检查该成员。即使 F 拥有同名成员，`F: C;` 也不能使类型项 F 属于结构类型 C。

#### S-data-not-structure

数据值不是函子或 Monad 等结构本身。

#### S-family-obj

`obj` 是结构契约中的普通字段。为 Option 提供的具名结构 `Option.monad: Monad` 显式取 `obj = X => Option[X]`，map、pure 和 bind 各自量化元素类型。使用该结构时，`Option.monad.obj(A)` 按定义展开为 `Option[A]`。若泛型契约需要保证 `obj` 与指定数据族一致，应通过共享的族参数或显式对应证据表达这项要求。

#### S-hom-not-fn

一般范畴的 Hom 未必是函数；不能把任意 morphism 组件直接当函数调用。

#### S-explicit-adapter

结构值由程序提供，可以显式组装、按名字选取，或由[局部约束](#s-implicit-parameter)恢复已保留的值。即使某个载体目前只提供一份具名结构，也不按载体、可见声明或导入顺序选取。字段形状相似、存在转换函数或同名成员均不足以引入隐式转换。

[类型和函数解释](#s-interpretation)使用已有主语，[默认匹配](#s-default-match)只补全模式。已核验的子类型转换（含[字段投影](#s-record-projection)）和已知目标声明的[精化引入](#s-refinement-intro)分别遵守自己的规则。任何一种展开都不能从候选集合中试选结构、操作或转换路径。

#### S-structure-not-data-eq

两个类型提供的具名结构值相等，不推出提供它们的名义类型相等。若结构 S 公开 `as type = carrier;`，则 `p: Id[S, a, b]` 经 `Id.map` 得到 `a.carrier ~= b.carrier`。从 `p: Path[S, a, b]` 通过 `Path.map` 得到 `a.carrier ~~ b.carrier`。两种证据都联系解释结果，不能代替定义相等。仅有载体相等也不足以恢复结构的其他字段相等。

### 作用域、默认值与可见性

声明父类型的 `<:` 只出现在子类型或分支的定义头，没有独立补全体。独立归属判断按 [S-membership-assertion](#s-membership-assertion) 检查已有项。

#### S-container-scope

每个源文件默认是一个模块，顶层声明直接属于这个模块，无需显式的外层 module 包装。不同文件有各自的模块作用域；显式 module 用于在当前容器中继续组织嵌套声明，模块名使用小写。

包记录模块和声明的归属及依赖，调用者通过库公开的模块和声明复用它们。语言标准核心包提供 `builtin`、`numeric` 和 `task` 三个约定模块。

每个模块的外层默认作用域预加载 `builtin` 的公开名字、[顶层运算符登记](grammar/prelude.sp)与内建静态名字 `Type`、`Purity`、`Pure`、`Runtime`。`builtin` 不公开单字母顶层标识符，双字母标识符须单独审核，目前仅有 `Id`。例如良基树名为 `WellFoundedTree`，[不预加载 `W`](conformance/cases/static/reject/builtin-single-letter.sp)；定宽机器数字 `U8`/`I8` 等置于 `numeric` 模块内，通过 `import numeric;` 访问，不占用 `builtin` 顶层命名空间。此限制不适用于用户声明、局部绑定或运算符。

除了 `Int`、`Rat`、`Scalar`、`Str`、`Option`、`Byte`（`= numeric.U8`）、`List`、`Array`、`Ref`、`ByteBuffer` 和 `Refined` 等基础类型，`Id`、`Path` 等也能直接使用。`numeric` 中的 `U8..U64`、`I8..I64`、`F32`、`F64` 须通过 `import numeric;`（或限定名）访问其类型与方法名；带后缀数字字面量按 [S-numeric-literals](#s-numeric-literals) 直接解析到规范类型身份。两族的运输与转换写作 `Id.transport`、`Path.transport`、`Id.to_path` 和 `Path.to_id`。预加载的 `refl` 和 `funext` 分别是 `Id.refl` 和 `Id.funext` 的透明别名。常值路径写作 `Path.refl(a)`，函数路径写作 `Path.funext(h)`。

[运算符登记](#s-operator)按词法嵌套继承。导入模块不会引入符号或扩充候选。即使调用方定义了自己的 `Int` 或 `Nat`，预设登记中引用的仍是标准库原声明。若要换用自己的实现，在当前作用域显式登记整个目标。

模块名 `builtin` 本身不预加载，使用 `builtin.refl`、`builtin.Path` 等限定名须写 `import builtin;`。本地声明（模块顶层的 `type`、`static`、`fn`、`overload`、`module`、`import`，以及内层 `let` 与参数）可以遮蔽预加载的裸名，不触发 `S-static-unique` 重复定义冲突。遮蔽后仍可通过限定名访问原声明。例如 `import fs;` 后，`fs.Path` 表示文件系统路径，裸名 `Path` 仍指预加载的立方路径类型。

语法固定展开的目标不受导入或同名绑定影响。`a ~= b` 和 `a ~~ b` 分别指向 `builtin.Id` 和 `builtin.Path`，`(:)` 与 `()` 指向标准库的零元组类型与值，`[]` 指向 `builtin.List`，`A when C` 使用 `builtin.Refined` 与 `builtin.Unit`／`builtin.Empty`。

模块项 `import m;` 在当前模块私有绑定包所供应的模块 m。同域名字冲突按 [S-static-unique](#s-static-unique) 检查。模块不存在是静态错误。沿限定名逐段检查可见性，保留声明的包、所属模块、参数与原语身份。导入不会把成员引入当前模块，也不会让其他模块经由此绑定访问被导入的模块。

例如 `import task;` 允许使用 [`task.Task`](conformance/cases/static/accept/task-nested.sp)，单凭这条导入不能使用[裸名 `Task`](conformance/cases/static/reject/import-unqualified-task.sp)。模块 `api` 导入 `task` 后，其调用者不能借 [`api.task`](conformance/cases/static/reject/private-module-import.sp) 访问它。导入的语法见 [G-scope-declarations](syntax.md#g-scope-declarations)。

`module` 是没有实例成员的容器。`type`、`module`、`static`、`fn` 和 `overload` 建立容器侧绑定，容器中可继续嵌套这些声明，没有固定的语法层数限制。`let` 是可执行结果块中的局部绑定，不得直接出现在文件顶层、模块体或类型体。模块层的值或类型别名使用 `static`。位于结果块中的容器侧绑定仍受外围词法作用域限制，可见性不能创建通向局部块的外部路径。

`field`、`property`、`method` 只能直接位于类型或分支，不能直接位于模块或结果块。嵌套容器按自身类别检查，外围类型不会赋予内部模块实例能力，外围函数也不会使内部模块允许 `let`；成员函数体或初值中的结果块则重新允许局部 `let`。

`fn` 在容器侧定义函数值，`method` 在实例侧定义函数值。两者按下表展开，保留层级、参数分组、依赖结果、纯度箭头、可见性与递归绑定。

| 源声明 | 展开 |
| --- | --- |
| `fn f(x: A) -> B;` | `static f: (x: A) -> B;` |
| `fn f(x: A) -> B { b }` | `static f: (x: A) -> B = (x: A) => { b };` |
| `method f(x: A) -> B { b }` | `property f: (x: A) -> B = (x: A) => { b };` |

签名中的参数可用于后续参数、依赖结果、`decreases` 度量和块体。按结果类型检查块体，省略结果注解时从块体推断。隐式参数沿用 [S-generic-inference](#s-generic-inference)。`method` 在 [S-member-lookup](#s-member-lookup) 的接收者环境中检查。`fn` 不额外绑定 self。

直接绑定已有函数用 `static` 或 `property`。例如给定 `factory: () -> (() -> Int)`，`static two: () -> Int = factory();` 在初始化时调用一次 factory。`fn two() -> Int { factory()() }` 在每次调用 two 时调用 factory。参见[函数值的调用案例](conformance/cases/dynamic/ok/function-value-bindings.sp)。

`property` 必须有类型和定义体，`method` 必须有定义。先确定独立 field 与分支，再在声明处的词法作用域中检查派生定义。先按 [S-receiver-scope](#s-receiver-scope) 解析引用，再把方法展开为函数值属性。表中展开保留已解析的绑定。对影响其他字段类型的定义，须先按 [S-member-specialization](#s-member-specialization) 检查依赖，不能假设正在形成的实例已经可用。普通函数 field 不注入 self。

实例证明要求使用普通 field。`field p: P;` 是证据值，`field p: () -> P;` 是零参证据函数。相应的固定证明可写为 `property p: P = proof;` 和 `method p() -> P { proof }`。派生证明可在布局封闭后引用实例成员，不独立参与对象相等。缺少证据时仍须补齐，不能当作公设。独立证明使用 `fn`／`static`，局部证明使用 `let`。

#### S-axiom

`axiom static name: T;` 在当前作用域中引入具有类型 T 的公设项，不要求也不接受实现体。T 必须是合法类型，名字、参数、宇宙与可见性仍须检查。`axiom fn name(x: A) -> B;` 声明对应的依赖函数项；调用仍按普通实参规则检查。它不产生定义归约方程，使用它得到的结论保留对该公设的依赖。

公设可直接位于模块、类型或结果块中。它属于容器侧名字域，不属于实例成员，不增加构造字段，也不引入隐式 self／Self。局部声明仍受词法作用域约束；类型中的公设不沿 `<:` 继承，缺失时不向父类型回退，实例也不能回退访问它。

公设的分号已经完成声明；不能再用同名 static／fn 补定义。反过来，缺少实现的 static／fn、未完成的证明义务 或未解洞不会自动成为公设。已有证明迁移为 fn／static 时保留证明体，不能借迁移把它改成未经证明的假设。

生成可执行代码时，若从所选入口或要求生成代码的导出仍可能读取公设的值，必须报错。只出现在[已擦除位置](#s-erasure)的公设保留在逻辑依赖中。若可执行代码的安全性依赖该公设，仍按 [S-safety](#s-safety) 拒绝。

#### S-primitive

原语按标准库包、模块、所属类型（若有）、名字、声明种类和签名登记。只有标准库包的 `builtin` 与 `numeric` 两个核心模块可以声明登记项；模块间依赖保持无环的声明顺序（`builtin` 可私有 `import numeric;`）。模块限定名和透明别名保留所引用的原语身份。`task` 等其他标准模块、用户包内同名的模块或成员、未登记的签名和函数局部的原语声明均为静态错误。

`primitive type` 按普通类型声明绑定层级、参数与成员名。`Int`、`Rat`、`Scalar`、`Str`、`Ref`、`ByteBuffer`、`HostHandle` 在 `builtin` 中，[`U8..U64`、`I8..I64`](#s-machine-int) 与 [`F32`、`F64`](#s-float) 在 `numeric` 中分别声明为 `primitive type`。类型正文可以包含成员签名和普通源码定义。`primitive fn` 与 `primitive static` 的实现由内核提供，普通函数须按 [S-definition-completeness](#s-definition-completeness) 完成定义。类型标记只指定类型族的来源，每个 `primitive fn` 或 `primitive static` 按自己的完整身份和签名核对。族级操作在所属模块及本族成员的作用域中检查，自行绑定使用的层级和参数。类型头的层级、载体和端点只绑定在形成签名中。例如 `Id.refl(a)` 从 a 推断载体及其宇宙，无需给出另一个端点。原语成员与其他类型成员共用 [S-associated-function](#s-associated-function) 的归属和作用域规则。

给定 `T: Type@<k>` 和 `x, y: T`，`builtin.Id[T, x, y]` 与 `builtin.Path[T, x, y]` 都属于 `Type@<k>`。显式宇宙注解须与此结果一致。引入与消去按对应族的内核规则检查，原语类型的正文不产生空记录构造或记录 η。`Id.refl` 和 `Id.induct` 按 [S-id](#s-id) 登记。`Path.induct`、`Path.induct_refl`、`Path.transport` 和 `Path.transport_refl` 按 [S-path](#s-path) 登记。`Path.refl`、`Id.to_path`、`Path.to_id` 和两族的[函数外延性操作](#s-equality)都按 `builtin` 中对应的纯函数体计算。

#### S-visibility

模块导入项始终私有。`type`、`module`、`static`、`fn`、`overload`、`field`、`property`、`method` 声明均可标注可见性，默认私有。分支继承所属类型的可见性，不单独标注 `pub`。来源修饰符写在可见性之后；公开用 `pub`，受限公开用 `pub(package.internal)`。`pub fn f` 对应 `pub static f` 的函数绑定。`let` 不接受可见性标注，不参与外部成员查找；需要导出的类型值使用 `pub static T = expression;`。导入名字或扩大公开范围不改变类型的原始所有权。

独立 field 的可见性限制构造、投影与模式中对字段名的使用。定义处可用私有字段重建值，域外可以用 `...` 忽略不可见字段，不能自行补写或提取它们。改变访问权限不改变该类型的[相等与重建](#s-equality)规则。

检查类型、定义相等或证据时，普通定义在所属模块内透明。类型及其成员归属最近的模块，嵌套模块与外层模块彼此独立。跨模块时，`pub` 和受限公开只控制名字的可见性；普通定义只有标记了 [`open`](syntax.md#g-scope-declarations) 才允许展开。`open` 不改变纯度、求值顺序或名字查找。限定名、局部别名、泛型实例化、成员绑定和默认初值都不改变定义的归属。

每次展开都以原检查模块为准，权限[不沿调用传递](conformance/cases/static/reject/open-not-transitive.sp)。例如 [`pub open fn next` 调用私有的 `open fn step`](conformance/cases/dynamic/ok/module-open.sp)，外部可以依次展开两者，却[不能直接写 `math.step`](conformance/cases/static/reject/open-private-name.sp)。去掉 `step` 的 `open` 后，外部仍可展开 `next`，但归约停在 `step`。

同一权限规则适用于守卫、递归调用以及依赖形参的转换。[跨模块调用 `values.latest` 时](conformance/cases/static/accept/recursive-dependent-open-helper.sp)，检查 `p` 需要继续展开 `go`。若[隐藏 `go` 的定义体](conformance/cases/static/reject/recursive-dependent-hidden-helper.sp)，即使对所有具体列表算得的指标都相同，调用者也无法完成这一步。两个表达式仍可[停在同一个不透明调用](conformance/cases/static/accept/conversion-same-private-call.sp)并通过转换。

若只写 `pub fn next`，模块内仍可以展开 `next(n)`，用 `refl(n + 1)` 证明 `next(n) ~= n + 1`。调用方可以[使用导出的证明](conformance/cases/dynamic/ok/module-law.sp)，但[不能自行展开](conformance/cases/static/reject/module-unfold.sp)，也不能把证明自动当成定义等式。`pub static T = Int;` 对外提供类型值 T，不提供 [`T ≡ Int`](conformance/cases/static/reject/opaque-alias.sp)。不展开实现也须按[特化后的签名](conformance/cases/static/accept/opaque-universe.sp)确定类型的宇宙层级，不得[降到第零层](conformance/cases/static/reject/opaque-universe-lowering.sp)。公开的构造器和字段仍有相应的引入、投影和消去规则。显式给出的字段值可投影，字段默认值、派生属性和实例方法的实现不跨模块展开。

语言已规定的计算规则属于签名契约，包括原语、归纳器（含 `Option`）、布尔字面量、整数、有理数、标量、定宽机器整数与自然数运算、[同一与路径](#s-id)的标准构造和转换、透明别名 `builtin.Byte`（`= numeric.U8`），以及 `Int.NonZero`、`Rat.NonZero` 与 `numeric` 各类型的 `NonZero` 精化条件。普通模块导出自定义精化类型，不会同时[公开私有谓词](conformance/cases/static/reject/byte-private-test.sp)。其他普通标准库函数也按声明逐个检查 `open`。模块边界不改变运行时调用，也不免除完整性、终止、严格正性和擦除检查。

#### S-definition-completeness

`type T;`、`cases` 内的 `C;`、`module m;` 都是完整的空体定义，等价于 `{}`，不等待后续补体。类型项的宇宙约束及实例要求仍须检查。没有额外要求的普通 `type T;` 定义空记录；无值类型须显式写 `type T { cases {} }`。再次定义同名容器是重复定义。

普通 `let`、`static`、`fn` 的带注解声明缺少初值／函数体时，是待完成义务，必须在同一所属作用域内补上唯一且类型、参数、可见性兼容的定义。分写的 `fn` 或 `static` 声明与定义须[一致标注 `open`](conformance/cases/static/reject/open-signature.sp)。完整定义不得再次定义；内层同名绑定也不补全外层声明。识别成功不表示完整性成立。实例 field 的要求可以保留给实例构造或子类型补全，不能当成空实现；证明 field 遵守同样规则。`property` 与 `method` 必须在定义处给出实现，不能留给子类型。

标准核心模块 `builtin`、`numeric` 与 `task` 的公开契约以[核心契约存根](contracts/)为准：存根给出类型、构造器、透明定义与函数签名，普通函数的计算由本文各规则的方程规定。实现按来源、模块、声明身份、可见性与完整签名核对登记的外部定义。缺失、重复或不匹配均拒绝。`task.run` 只能在 `~>` 中按 [D-task](#d-task) 使用共用执行器。操作系统路径、文件与结果类型等其余标准库模块不属于本规范。第三方平台的[私有宿主模块](#s-platform)无权替换这些核心契约。外部实现本身不提供定义归约方程或证明。

未完成的普通定义总是提示补函数体或初值。只有原位置允许给 `fn`／`static` 加修饰符，且能确认该绑定的所有用途都会擦除时，才可建议在原关键字前添加 `axiom`。公开接口的调用方式未知时，只提示补定义。

#### S-platform

一个最终程序选择一个平台，由它管理启动、事件循环与关闭。平台可组合多个服务。独立运行的另一个程序另行选择平台。检查库、纯定义与独立表达式无需为它们伪造可执行入口。

子进程和多线程计算由所选平台按需提供。语言不预置程序名、进程句柄、线程、锁或权限声明。提供进程捕获的平台公开纯计划 `process.capture(cmd)` 和运行时入口 `process.run(cmd)`。计算服务和进程服务可以使用同一请求与依赖应答族，跨线程的数据受下述宿主边界约束。模块可见、项目声明需求或持有提交凭证均不授予启动程序的权限。

1. **选择来源。** 最终项目指定应用入口绑定、平台包的确定来源与目标。平台清单定位契约模块中的连接函数、向应用开放的模块和一个平台私有的宿主声明模块。解析保留实际的包、模块和声明身份。同一依赖图中出现第二个生命周期所有者、来源有歧义或目标不匹配，均在执行前拒绝。可以选择第三方平台。
2. **限制导入。** 应用按 [S-container-scope](#s-container-scope) 用 `import cli;` 等整模块导入。平台专用包须声明依赖同一平台并获得最终项目明确接受。普通库只见自身的依赖，不能因被应用调用就获得平台模块。即使平台内部的某个宿主声明为 `pub`，应用及其库也不能导入宿主声明模块。平台公开模块的成员仍按 [S-visibility](#s-visibility) 检查。向库显式传递回调或能力记录仍是普通传参。
3. **检查应用与导出。** 连接函数有形如 `connect(app: App) -> Exports` 的普通单参数纯函数类型。参数须在运行时可用。按普通类型规则将所选入口作为这个实参检查，允许入口私有，也允许应用值本身是函数或包含多个回调的记录。[入口类型不符](conformance/cases/static/reject/platform-entry-mismatch.sp)或[连接时执行运行时调用](conformance/cases/static/reject/platform-eager-connect.sp)均拒绝。宿主只能调用结果记录里公开的入口字段。宿主所需的入口与实际导出须逐项一致。应用无需接收汇总全部宿主操作的参数。
4. **检查宿主操作。** 只有选定平台私有宿主文件的顶层可写 [`pub extern fn`](syntax.md#g-extern)。签名必须单态、使用运行时箭头且符合下述数据通道限制。[未选中的模块](conformance/cases/static/reject/extern-outside-host.sp)即使同名也无权这样声明。为兼容既有平台，在同一位置的普通公开无体运行时函数签名视作隐式外部操作。两种形式按同一声明身份装配，均不得在源码中补体、引入逻辑假设或参与纯归约。其他同名声明仍按 [S-definition-completeness](#s-definition-completeness) 检查，见[未选择的同名模块](conformance/cases/static/reject/platform-unselected-host.sp)。装配核对来源、目标、模块、操作名、可见性及完整签名，包含纯度与调用约定。缺失、重复、额外、不匹配或目标无法表示的绑定均拒绝。这个通道不得引入纯函数、原语、归约规则或证明。实际宿主须履行声明的行为契约，签名检查不能证明设备确实执行了操作。
5. **检查数据通道。** 宿主声明模块使用预加载的 `builtin.Byte`（即 `numeric.U8`）。`List[Byte]` 对应独立的有长度字节缓冲通道，可作参数和结果。按归约后的类型身份核对，拒绝 `List[Int]`、同名仿制类型、[越界字节字面量](conformance/cases/static/reject/platform-byte-out-of-range.sp)以及用文本通道替代。`Ref`、`ByteBuffer`、任务凭证、闭包与宿主环境不得借此跨越接口。
6. **检查资源操作。** `HostHandle` 是不透明原语类型，只有宿主可以签发，拒绝[记录构造](conformance/cases/static/reject/platform-forged-handle.sp)。接收它的私有宿主操作必须返回 `HandleResult[A]`，包含成功的 `Ok { value: A }` 与失效的 `StaleHandle`。其中 `A` 是支持跨界的普通数据。公开接口可自行处理这个结果。保存、复制或捕获句柄并不保证以后仍能使用它。

实现可以将这些操作交由普通 Spore 函数记录提供。记录按操作名及完整函数类型逐一对应，构造记录的函数须纯，真正调用操作才可产生效果。提供者只能看到所需接口和显式传入的能力，不得依赖待实现的操作本身。工具链须保留显式与隐式外部声明的身份及其实际绑定，以便分别列举声明与入口依赖。静态装配不授予运行时权限。

清单编码、目标支持的外部类型与原生表示由工具链说明。上述检查不要求新增源码声明形式。静态可见、实例授权与一次操作能否成功分别判断。实例上的调用见 [D-platform](#d-platform)。

#### S-member-defaults

`field name: T` 声明实例的一项独立组成，可以是数据、函数、类型或证明。`field name: T = e` 在显式记录构造省略实参时采用 e。[精化引入](#s-refinement-intro)为见证生成显式的洞，不属于省略实参。构造者仍可提供其他合法值，子类型也可改写默认值。默认值不建立所有实例都满足的定义方程。field 不规定物理存储或可变性。

默认初值不得访问或捕获正在构造的实例及其成员，包括通过闭包、property 或 method 间接访问。它可以引用声明参数、外部常量、函数及其他完整值。字段类型仍可依赖其他字段。选定最终值后须重新核验依赖类型与证明。作用域中的同名函数不会自动填充实例 field。

#### S-member-specialization

只有继承来的独立 field 可以特化。对每个继承要求，先实例化父类型参数，再按下列规则决定当前类型的独立组成。普通类型和分支使用同一规则。

1. 省略声明时继承原 field 及其默认值和擦除标记。用兼容的 field 改写默认值后，它仍是独立组成，后代可以继续特化。普通（非擦除）继承字段不能用 `erased field` 满足；继承来的 `erased field` 可以保持 `erased field`，也可以由兼容的普通 `field`、`property` 或 `method` 满足。
2. 同名 property 给出固定值定义，同名 method 给出固定函数定义。以 [S-member-lookup](#s-member-lookup) 展开后选取的值检查原要求，不将隐式接收者计入要求的参数。签名必须兼容，不能缩小可见性、收窄函数输入或丢失依赖约束。使用 [S-variance](#s-variance) 允许的转换时也须满足路径一致性。
3. 特化取代原默认值，移除当前类型中这一项独立构造要求。此后该成员在这条继承链上固定。不得以 field、property 或 method 重开、遮蔽或重复实现，即使再次写出相同定义也拒绝。其他子类型可以分别实现仍开放的父要求。
4. 所有依赖该成员的字段类型、默认项和证据都要代入选定的实现并重新检查。例如将 `field Element: Type;` 特化为 `property Element: Type = Int;` 后，`field value: Element;` 需要 Int 实参。若形成字段类型必须先取得尚未形成的实例或假设待证结论，则拒绝。

派生成员必须保持当前视图下的相等。取 property 值（包括取得绑定函数）须纯且可证终止，不能借助构造中的 self、未解洞或运行时调用。检查包括经父视图转换、其他派生成员和普通函数的传递依赖。仅把循环包在闭包中不构成终止证明。函数的调用与取值分别检查，调用进入类型、证明或纯全计算时同样需要纯性与终止性。可证明减小的递归仍依通常的递归规则检查。

[面积与正方形](conformance/cases/dynamic/ok/square-area.sp)中，Rectangle 将 area 固定为宽乘高。Square 可以再将 width 和 height 固定为 side，但不能改写 area。[读取器](conformance/cases/dynamic/ok/reader-specialization.sp)中，Reader 的 read 是可配置的函数 field，StoredReader 用读取 stored 的方法固定它。父类型的 read_twice 从 Reader 视图读取该函数。

#### S-parameter-constraints

`x: A` 引入项参数，`B <: A` 引入有上界的类型参数。关系证据参数写 `_: (A <: B)`。这些约束不向全局注册关联，也不与普通归属混同。

以本次声明的参数为主语时，`where` 判断与参数组内的约束共同限制合法实参。例如 `type F[T] where T: Type, T <: Base` 要求 T 为满足上界 Base 的类型。`type G[m: Monoid]` 则接收结构值。多条归属须有唯一的主类型，其他判断可由定义相等或已核验的视图导出，不能假设 `T: Type, T: Monoid` 同时成立。检查定义时可使用这些前提，应用时须逐项核验。

#### S-where

类型／分支的 `where` 在声明的层级与参数作用域内解析。每条判断的主语须解析到本次声明绑定的参数，或当前类型／分支本身。参数按 [S-parameter-constraints](#s-parameter-constraints) 检查。当前定义用本地名及按声明顺序给出的自身参数指代，如 `F[T, U]` 或 `Cons[k: Nat]` 中的 `Cons[k]`。省略层级组时沿用当前声明的层级参数。显式实参须对应当前定义，不能借此约束其他实例、未应用的族或无关的已有类型。例如 `type A where B <: C` 中，若 B 是外部类型，则拒绝该声明。

以当前定义为主语时，判断是定义必须满足的义务。检查器先收集参数约束，再在这些前提下核验当前类型项的[宇宙约束](#s-type-item-membership)和子类型关系，列表顺序不改变判断的角色。当前定义的义务不能充当其自身的证明。

### 关联完整性、一致性与所有权

#### S-relation-completeness

显式父类型只能在子类型自身的类型或分支定义头声明。记录还可在同一原定义内用 [S-record-projection](#s-record-projection) 声明投影关系。简写 `type Child <: Parent` 与 `type Child where Child <: Parent` 建立相同的检查义务。关系必须由继承或已有的 field、合法默认值、派生成员和所需证据满足，否则报 `E_RELATION_INCOMPLETE`。不能用丢弃源观察的任意函数充当子类型。

`Child <: Parent` 在定义 Child 时继承 Parent 的实例契约。先检查 [成员特化](#s-member-specialization)，只有仍然独立的 field 进入 Child 的构造要求。已固定的成员不能被后代重开。

定义完成后，任何作用域或包都不能为 Child 补充父类型。重开同名声明、经透明别名指定旧类型、在另一个声明的 `where` 中让旧类型充当主语均须拒绝。需要适配既有类型时，可以定义新的包装类型或显式转换函数。

检查父类型时先解析透明别名。目标为普通父类型时，子类型可以是普通记录或归纳类型；目标为归纳根时，子类型必须归纳，并覆盖父根的分支。普通类型不能直接把另一个归纳根当作父类型，应指向其具体分支。cases 中指向所属家族索引的子句仍由 S-index 检查。

这不破坏传递性：若定义头给出 `Tagged <: Message.Ping`，且 `Message.Ping <: Message`，则 `Tagged <: Message`，泛型约束 `[T <: Message]` 可由 Tagged 满足。查询已有关系不同于在定义头新增关系。`<:` 不隐含调用父类型构造器。

| 子类型形状 | 父类型形状 | 定义头关系 |
| --- | --- | --- |
| 普通记录／普通分支 | 普通记录／普通分支 | 核验父类型的实例 field 要求 |
| 带 cases 的类型 | 普通记录／普通分支 | 每个可用分支都满足父类型的 field 要求 |
| 普通记录／普通分支 | 带 cases 的根 | 不能直接声明；应指向其具体分支 |
| 带 cases 的类型 | 带 cases 的根 | 核验子类型全部分支均被父根覆盖 |

`type Box[T] where Box[T]: Type, Box[T] <: Container[T]` 分别检查类型项的宇宙与实例到 Container[T] 的关系。每条判断的主语由该条显式给出，前一条的目标不会成为下一条的主语。参数上界、关系证据、归属断言和表达式中的 `<:` 都不登记新的名义关系。

已建立的关系使源值可按目标契约使用。内核没有原生子类型：源类型 S 与期望类型 T 都已确定，且二者定义不相等时，检查边界插入 `coerce_{S <: T} : S -> T`。对 T 的每个独立 field，按已核验的成员对应从完整 S 值投影字段、求派生值或取得绑定函数，必要时采用合法默认值或按 S-variance 提升。T 自己的派生定义不传参。例如 `s: StoredReader` 的转换展开为 `Reader { read: s.read }`，不会先调用 `s.read()` 或重新采用 Reader 的默认值。转换结果不提供恢复隐藏源类型的能力。统一只求解类型相等，不把 `<:` 当成待解元变量的约束。绑定注解、实参检查与返回类型检查中的向上使用都须有已核验的关系，不能把显式组装另一结构的函数自动当作关联。

关系保持相等：S 下相等的值经同一条 coercion 后在 T 下相等，反方向不成立，见 S-equality。直达 coercion 与复合 coercion 必须定义相等或有已核验的相干性证据，见 S-path-coherence。

#### S-path-coherence

同一起点、终点和参数实例化的所有 coercion 必须属于一个已证明的语义等价类。检查新子类型时，合并它声明的全部父路径和各父类型已核验的路径。后续导入不得改变既有类型的父关系。菱形本身不被禁止。基础记录投影的复合应当定义相等；归纳容器上的结构递归 coercion 只保证命题相等，其相干性证据在定义关系时检查。可为每个输入 x 给出两次转换结果在目标视图下的 `Id`。缺少这条等价时报阻断构建的 `E_PATH_COHERENCE`。

同一结构值通过多条子类型路径到达共同视图时也遵守这条规则。例如[共享的字段投影](conformance/cases/static/accept/where-shared-projection.sp)可沿两条路径得到同一个 n。[独立且冲突的派生值](conformance/cases/static/reject/incoherent-derived-diamond.sp)无法给出一致的投影。两个分别具名的结构值没有彼此相等的要求。

比较的是 coercion 产生的 field、默认值、派生定义和绑定接收者后的函数值。同一要求经多条路径到达时只保留一份一致解释。另一条仍开放的路径不能重开已固定的成员。未解洞不能充当一致性证据。不得用最短路径、声明顺序或先找到的子句绕过检查。

#### S-variance

类型与分支的泛型参数默认**不变**（不写变型标记时，即使参数只出现在协变或逆变位置，也不会在不同参数实例间插入隐式 coercion）。要允许参数沿子类型关系提升或逆转，必须在声明头显式标注：`+A` 声明协变（`A <: B` 推出 `F[A] <: F[B]`），`-A` 声明逆变（`A <: B` 推出 `F[B] <: F[A]`）。变型标记只出现在类型或分支声明头的参数位置，不出现在 `fn`、`property`、`method`、`field` 或函数／lambda 参数组中。

检查器依据成员的极性核验声明的 `+`／`-` 标记：

- **协变（正）位置**：结果位置、元组与依赖对的分量、`Id` 和 `Path` 的载体、只读 `field` 和 `property` 的结果位置、`method` 的返回位置，以及归纳分支中对应的正位置。
- **逆变（负）位置**：函数（包括函数值 property）与 `method` 的显式／隐式参数位置（包括函数型证明成员的输入参数，如 `field prop: (x: A) -> P(x)`），在负位置嵌套时极性反转（负中负为正）。
- **不变位置**：未标 `+`／`-` 的泛型参数实参位置、受分支索引等式约束的索引参数位置（如 `Vec[+A, n: Nat]` 中的 `n`），以及未来可能引入的可变位置。

同一参数声明为 `+A` 却出现在负位置或不变位置，或声明为 `-A` 却出现在正位置或不变位置，均静态拒绝。

已核验的 coercion 按类型构造提升：

- 非依赖函数采用参数逆变、结果协变。真依赖函数 `(x: A) -> B(x)`（x 在 B 中自由出现）的参数转换须属于下述定义相干子关系 `<:_def`，结果在代入后按一般 `<:` 协变。
- 元组与非依赖对的各分量按一般 `<:` 协变。真依赖对的首分量须属于 `<:_def`，依赖分量在代入后协变。
- 对 `p: Id[A, x, y]`，沿 `c: A -> B` 的提升是 `Id.map(c, p): Id[B, c(x), c(y)]`。当 p 为变量时，该项保持中性。恒等提升与复合提升只满足由 `Id.induct` 逐项证明的命题级相等。在依赖函数变型和 `S-path-coherence` 中，`Id` 的 Kan 结构不提供定义级复合。
- `Path[A, x, y]` 对载体协变，`coerce(p) = @i => c(p@i)`，端点随之变成 coercion 后的端点。
- 记录按父视图的独立 field 给出对应值，包括特化产生的值，具有定义级 η。
- 标明 `+`／`-` 的归纳容器沿构造子做结构递归。递归 coercion 满足命题级 η，不自动成为定义相等。未标 `+`／`-` 的参数保持不变，不产生隐式 coercion。

检查器不从未标注参数的出现位置或索引反推容器的协变／逆变关系。

上述构造按常规的强制子类型理论分成两个嵌套的预序。定义相干子关系 `S <:_def T` 由定义相等、记录与分支的字段投影（含 `as super` 与 `refines`）、各分量均为 `<:_def` 的元组与依赖对、`Path` 的逐点提升以及参数和结果均为 `<:_def` 的函数生成，其 coercion 满足恒等 `c(x) ≡ x` 与复合 `c₂(c₁(x)) ≡ c₃(x)` 的定义相等。一般子类型 `S <: T` 在此之上加入 `+`／`-` 归纳容器的结构递归与 `Id.map`，它们只满足命题级复合。两个关系都自反且传递。依赖位置只接受 `<:_def`，因此代入后的类型由定义相等对齐，传递性在全语言范围内成立；需要沿命题级转换的依赖位置须显式运输。

变型与路径一致性仍登记为 `documented`。[声明头检查](conformance/README.md#运行与校验命令)只核验可从本地声明直接判断的条件，未实现变型极性检查、路径相干性或证明检查。

### 泛型与索引

#### S-generic-placement

泛型参数归属声明位置。父类型参数写在 `X[A].L`；分支类型自己声明的参数写在该类型名之后。`Fin[n: Nat]`、`Vec[A: Type, n: Nat]` 与 `Expr[A: Type]` 直接声明参数／索引，不用箭头伪装未绑定参数。

分支使用外层绑定的参数；显式指向所属族的索引会约束该分支可出现的实例。例如 Vec[A,n] 中的 `Nil <: Vec[A, nat_zero]` 要求 n 与 nat_zero 相符。分支自有参数仍写在分支名后，例如 `Cons[k: Nat] <: Vec[A, nat_succ(k)]` 对应路径 `Vec[A, nat_succ(k)].Cons[k]`。部分路径 `Vec.Cons` 可由构造字段或期望类型补齐参数；这是推断，不是将参数移动为 `Vec.Cons[A,k]` 的别名。匹配分支时可用这些等式细化外层索引。

#### S-implicit-parameter

`[]` 允许调用者省略实参并请求推断。声明处逐一检查隐式参数的推断来源，检查结果只影响诊断。函数、方法、一等隐式函数类型和参数自带的隐式参数组遵循同一规则。隐式 lambda 按已确定的函数类型检查。省略返回注解时使用推断得到的签名。名义类型和分支仍按各自的形成规则检查。构造时可以从字段和期望的家族实例取得约束。

- 找到推断来源时不警告。某次调用能否省略该实参还取决于当时的约束。
- 确定没有来源时，在该绑定处报告 `W_IMPLICIT_UNINFERABLE`，保留声明。无论是否已有调用、是否每次都补传该实参，诊断相同。
- 来源取决于尚未确定的实例或尚不能完成的归约时，暂不警告。调用时仍须按 [S-generic-inference](#s-generic-inference) 求解。

推断来源按以下方式判断。

1. 从显式输入的类型、接收者的静态类型和可能的期望结果类型开始。按定义相等展开透明别名和已知计算。可从类型本身、同一名义类型的参数和索引、函数的输入和结果、依赖对的分量或相等的载体和端点取得约束。纯度参数按 [S-purity](#s-purity) 从回调契约取得约束。
2. 一个隐式输入可以确定后，它的类型也能为更早的参数提供约束。例如从 `p: a ~= b` 确定两个端点，也可确定端点的类型。按绑定身份追踪，嵌套作用域的同名参数不能提供外层约束。仅有隐式参数间的依赖而没有起点时不能推断。
3. 只采用局部约束允许的求解途径。例如 `(x: A) -> B(x)` 可将对不同绑定变量的模式应用与期望函数类型对齐，抽象出族 B。若传入的显式族 F 可实例化为 `x => Tagged[x]`，则 `F(b)` 可展开到能确定 b 的索引。若 F 已固定为常值族，展开后 b 消失，该位置不提供约束。不得假设任意函数或投影可逆，也不得使用函数体中的分支、参数名、默认猜测或运行时需求作为来源。

按 [S-interpretation](#s-interpretation) 区分类型位置、被调用位置和普通值位置。对已选定的 `as type` 或 `as fn`，先代入接收者和所属类型的参数，再按定义相等归约可计算的应用，最后从归约结果判断推断来源。代入须保留绑定身份和实参已经接受的解释。例如，形参要求 `Type` 时，若传入的 m 已展开为 `m.carrier`，把该形参用作相等端点也只保留载体。相同的局部约束归约到同一表达式时，推断来源相同。不能仅凭解释体读取了接收者或实参中写出了参数名就认为该参数可恢复。

若 `m: Monoid` 的 `as type = carrier;` 选择载体，则 [`x: m`](conformance/cases/static/accept/implicit-structure-carrier.sp) 和 [`x: m.carrier`](conformance/cases/static/accept/implicit-structure-projection.sp) 给出同一约束。知道载体无法确定结构值 `m`。若 `m: MonoidOn[A]` 的解释为 `A`，展开后仍可约束 `A`，无法据此选出 `m`。若声明 `type Element[m: Monoid]`，则 [`x: Element[m]`](conformance/cases/static/accept/implicit-structure-index.sp) 按值保留 `m`，可从该索引确定它。相等的端点同样保留值。

例如，结构同时声明 `as type = carrier;` 和 `as fn: Type -> Type = X => carrier;` 时，[`x: m`、`x: m(Int)` 和 `x: m.carrier`](conformance/cases/static/accept/implicit-interpretation-projection.sp) 都只约束载体，均无法确定 m。声明处警告，补传 `read[first](0)` 合法，[`read(0)`](conformance/cases/static/reject/implicit-interpretation-omitted.sp) 缺少结构实参。若函数解释改为 `X => List[X]`，[`m(Element[m])`](conformance/cases/static/accept/implicit-interpretation-index.sp) 归约为 `List[Element[m]]`，保留了可确定 m 的值索引。若调用的是尚未确定的函数字段，则不能假设它保留或丢弃了实参。

单凭 `[X: Type] -> Type` 无法判断结果是否保留 X。检查[透明类型族](conformance/cases/static/accept/implicit-family-reduction.sp)时，可以对族应用做定义相等允许的归约。若 `F = [X] => List[X]`，将 `F[_]` 与 `List[Int]` 对齐可从元素类型确定 `X = Int`。若 `K = [X] => Int`，展开后 X 消失，声明处警告。`K[Bool]` 合法，[`K[_]` 与 `Int`](conformance/cases/static/reject/implicit-constant-family-hole.sp) 对齐仍缺少 X 的解。抽象族只有签名时，不假设其应用可逆或恒定。

[`choose` 的 flag](conformance/cases/static/accept/implicit-selection-input.sp) 不能从两个 `Int` 输入或 `Int` 结果确定。`choose[true](1, 2)` 合法，[`choose(1, 2)`](conformance/cases/static/reject/implicit-selection-omitted.sp) 则在应用处报错。若接口要求调用者每次都明确选择，也可以写成[普通参数](conformance/cases/static/accept/explicit-selection-input.sp)。

#### S-generic-inference

声明头的 `[]` 与一等隐式函数类型 `[A: Type] -> B`／`[A] -> B` 绑定隐式参数，`()` 绑定显式参数。两者均可接收类型或值，后续参数及结果类型可依赖前面的绑定。隐式参数组中省略约束时由上下文推断，不默认补成 `Type`；checking 模式下，期望类型为 `[A] -> B` 时可在外层自动插入对应的隐式 lambda 抽象，显式书写时使用 `[A] => e`。调用者可以省略整个隐式实参组，也可以用后缀 `f[T, value]` 按声明顺序逐项补传。每个补传的实参都须满足对应参数在前序代入后的约束。独立的 `[...]` 仍按 S-list-literals 解释。

每次应用独立求解。[声明处的警告](#s-implicit-parameter)不参与求解，也不改变应用的合法性。省略的隐式实参与位置上的 `_` 产生待解变量。局部约束必须确定唯一解（按定义相等合并）。约束不足、存在多个不等价的解或约束矛盾时，拒绝该次应用。可用补传或类型注解消除歧义。例如 `fn empty[A: Type]() -> List[A] { [] }` 可由期望的 `List[Int]` 推断 A，缺少期望类型时须写 `empty[Int]()`。按位置补传也要满足全部约束。`@{}` 创建独立的未完成目标，按 [S-holes](#s-holes) 检查。

例如[泛型守卫调用](conformance/cases/static/accept/match-generic-recursive-guard.sp)中，`latest(bs, false)` 从参数推出 `A = Bool`，同一分支中的 `latest[Int](xs, 0)` 使用 `A = Int`。两次调用各自在已确定的实参下展开。同一声明中的[递归调用](conformance/cases/static/accept/recursive-index-generic-open.sp)沿用当前类型实参。

若元组实参的依赖类型要等隐式参数求解后才确定，按声明顺序把已检查的前项代入后项，逐项核对原来的分量。例如 [`expose((true, Bool, false, refl(false)))`](conformance/cases/static/accept/eliminate-tuple-inferred.sp) 从第一项推得 `A = Bool`，第二项决定第三项的类型，第四项必须证明 `false ~= false`。换成 [`refl(true)`](conformance/cases/static/reject/eliminate-tuple-inferred-proof.sp) 就无法通过。这个规则只用于构造元组，不能把任意独立分量的元组类型当作依赖元组的子类型。

分量仍按原顺序各求值一次。后项需要用运行时结果作索引时，按 [S-purity](#s-purity) 使用[已保存的值](conformance/cases/static/accept/eliminate-tuple-saved.sp)。[重新读取同一个引用](conformance/cases/static/reject/eliminate-tuple-reread.sp)不能沿用先前测试得到的等式。补传隐式参数也遵守同一要求。

推断只使用局部约束，不按名字或导入顺序搜索结构，也不假设能从 `F.obj(A)` 反推出 F 或 A。隐式的值参数可用于计算，参数分组本身不决定擦除。当载体相同的两份结构都符合已知约束时，[`combine(6, 7)`](conformance/cases/static/reject/implicit-structure-ambiguous.sp) 无法确定所用的结构，可以写 `combine[addition](6, 7)`。显式选择操作的结构值也可作为普通参数，如 `app_zip(F)(x,y)`。普通参数没有自动柯里化，这里第一步必须确实返回函数。

推断让实际参数与期望类型共同提供约束，并保留显式补充方式；不导入 typeclass、trait 或默认值规则。

#### S-index

`cases` 中的 `<:` 可以明确所属家族的索引，如 Fin[n: Nat] 中的 `Zero[k: Nat] <: Fin[Nat.Succ { previous: k }];`。在 `where` 中写成 `Zero[k] <: Fin[Nat.Succ { previous: k }]` 也按分支注入检查。其他目标适用 [S-relation-completeness](#s-relation-completeness)。索引约束的最终核心展开仍见待定设计。

没有显式指定所属实例时，使用所属类型当前已固定的参数；不能根据分支参数的名字或位置猜测家族索引。无法确定时须显式给出，矛盾或歧义的所属实例均拒绝。表达式注解或构造位置写错索引同样不合法，不再使用分支专用的 `->` 返回注解。

### 宇宙与证明

#### S-universe

本节用 A 表示展开[类型解释](#s-interpretation)后的注解。例如在 `s: Schema` 且 Schema 声明 `as type = carrier;` 时，`x: s` 对应的 A 是 `s.carrier`。层级约束作用于该投影的结果。

普通项使用分层类型宇宙 `Type@<u>`，统一容纳数据、类型族、命题与证明证据，不再设置独立的 `Prop` 宇宙。显式层级实参沿用 `@<...>`，声明层级参数写在名字前，例如 `fn@<u> f`、`type@<u> T`。省略层级实参组表示待推断，不默认填 0。`Type`／`Type@<u>` 是语言内建的宇宙形成构造，不由[核心契约](contracts/builtin.sp)的 `primitive static` 声明；在词法上 `Type` 仍是普通名字（不作硬关键字），其内建宇宙含义由名字与类型检查确定。

**省略与泛化。** 在具名声明的形参约束中，每个省略层级的 `Type` 引入新鲜层级未知量。先用签名和定义的形成约束求解，按定义相等合并已确定相同的层级。对仍可任意取值、且定义对所有取值成立的独立形参层级，按首次出现顺序在显式层级参数后泛化。不能泛化相互冲突、受未解约束限制或只由正文引入的未知量。等价的显式签名可直接写出所有层级。裸 `Type` 始终表示 `Type@<_>`，即一个待解层级，不默认取 `Type@<0>`。省略约束的隐式参数 `[A]` 在上下文要求它为类型时同样得到 `A: Type@<_>`。这一泛化适用于所有可带层级参数的具名声明（`type`、`case`、`fn`、`method`、`property`、`static`、`let`），包括其注解和初值。层级多态的项用作一等值时在使用处以新鲜层级实例化，若这些层级只受所在具名声明的签名约束，就随该声明一起泛化，例如 [`static copy: [A] -> A -> A = identity;`](conformance/cases/static/accept/universe-inferred-generalization.sp)。只有在单态使用点仍未解的层级才报错。

`x: A` 的 A 必须本身具有适当的宇宙归属。A 可以是类型声明、别名、函数结果或字段投影。仅有 `A: C` 且 C 属于宇宙不足以推出 A 本身属于宇宙。类型形成时根据参数、独立 field 和分支等推断层级。派生定义的签名及定义体须各自良构，不作为额外的独立 field 抬高记录的层级。`type A: Type@<u>` 与 `type A where A: Type@<u>` 都要求该层级与 u 相等。省略宇宙归属时仍须解出形成约束。`Type@<u> : Type@<u + 1>`，不能从源码拼写推出自包含或宇宙缩小。层级的源码拼写见 [G-level](syntax.md#g-level)。

层级表达式的下列等式由层级检查器识别，不要求用户提供 `proof`：

```text
u + 0                         = u
(u + 1) + 2                   = u + 3

u \/ 0                       = u
u \/ u                       = u
u \/ v                       = v \/ u
(u \/ v) \/ w               = u \/ (v \/ w)

u \/ (u + 1)                 = u + 1
(u \/ v) + 1                 = (u + 1) \/ (v + 1)
```

`u + n` 只是 n 次后继的简写，不表示层级是普通 `Nat` 项，也不开放一般算术。

#### S-universe-cumulativity

类型宇宙非累积。已确定的归属不能隐式提升或降低到另一层。

#### S-builtin-mltt

对 `A : Type@<u>` 与 `B : A -> Type@<v>`，依赖函数与依赖对都在 `Type@<u \/ v>`。在良构上下文中，应用 `f(a)` 或 `f[a]` 的结果类型为 `B(a)`。依赖对 `(a, b)` 要求 `b : B(a)`；对 `s` 投影得到 `s.0 : A` 和 `s.1 : B(s.0)`。替换须避免变量捕获，转换在已检查类型之间使用定义相等。空类型、单元、可选类型 `Option`、二元和、布尔、自然数、列表与良基树各自的动机可以进入独立层级的 `Type`。严格正的良基树 `WellFoundedTree[A, B]` 只有一个构造子 `Node`，其 `label: A` 决定直接子树的索引类型 `B(label)`。当它是 `Empty` 时节点是叶子，当它是 `Bool` 时节点有两棵子树。`WellFoundedTree.induct` 的步骤按索引取得对应子树的归纳结果。同一类型 `Id` 的归纳动机可取任意 `Type@<v>` 中的类型。

[标准归纳族](contracts/builtin.sp)按族提供 `induct`。它们共用命名约定，不共用一个固定签名。普通归纳声明可直接用 [match](#s-match) 消去，不要求声明者先写 `induct`，也不隐式新增同名成员。为兼容已发布的包，旧名 `List.inductor` 是 `List.induct` 的弃用透明别名，没有独立的计算规则。

#### S-id

对于 `A: Type@<u>` 和 `a, b: A`，`a ~= b` 固定形成 `builtin.Id@<u>[A, a, b]: Type@<u>`。`refl(a)` 见证 `a ~= a`。给定动机 `C[x: A]: (q: Id[A, a, x]) -> Type@<v>`、`d: C(refl(a))` 和 `p: Id[A, a, b]`，消去式 `Id.induct[A, a, b](C, d, p)` 具有类型 `C(p)`。端点 `x` 由证据的类型推断，`C(p)` 展开为 `C[b](p)`。动机可以同时依赖另一端点和证据。

`builtin.Id` 在维度上下文中具备 Kan 结构，允许沿[路径](#s-path)运输同一证明。反身计算 `Id.induct[A, a, a](C, d, refl(a)) ≡ d` 在这些上下文中仍是内核的定义等式。由 `Id.induct` 定义的 `Id.transport(F, Id.refl(a), v) ≡ v` 在任意依赖族上成立，也适用于开放项。`≡` 是检查器的转换判断。持有 `p: a ~= b` 可以沿 p 运输，不能据此让转换检查器直接把 a 和 b 视为定义相等。

`Id` 的消去遵循上述 `Id.induct`。依赖匹配必须能展开为合法消去，不能仅凭两端已固定为 a 就把任意 `p: a ~= a` 替换为 `Id.refl(a)`（K）。例如，即使正在消去一个自环，`Id.induct` 的动机也要对任意 `x: A` 和 `q: a ~= x` 成立。全局相等证明唯一性（UIP）、证明无关性与自动擦除均无此规则依据。`Id.is_prop(A)` 表示 `(x: A, y: A) -> (x ~= y)`，`Id.is_set(A)` 表示 `[x: A, y: A] -> Id.is_prop(x ~= y)`。只有给出 `Id.is_set(A)` 的证据 h，才能用 `Id.by_uniqueness(h, p, q)` 构造 `p ~= q`。[固定另一端点的反例](conformance/cases/static/reject/id-fixed-endpoint-motive.sp)

#### S-path

对于 `A: Type@<u>` 和 `a, b: A`，`a ~~ b` 固定形成 `builtin.Path@<u>[A, a, b]: Type@<u>`，按该原语族的定义等式展开为 `@i -> A@[i = 0 => a, i = 1 => b]`。`Path.refl(a)` 是常值路径 `@_ => a`。对于 `p: a ~~ b`，`p@0 ≡ a`、`p@1 ≡ b`。`@i => t` 的两个端点都须通过定义相等检查。[结构维度](dimensions.md)

立方结构只作用于 Kan 类型。按结构判定：`Int`、`Rat`、`Scalar`、`Str`、`numeric.U8..U64`、`numeric.I8..I64`、`numeric.F32`、`numeric.F64` 等纯原语、宇宙 `Type@<u>`、纯箭头 `->`、元组与依赖对、只含 Kan 独立字段的记录与归纳类型、`Id`，以及载体为 Kan 类型的 `Path` 和维度类型都是 Kan 类型。含运行时箭头 `~>`、未确定为 `Pure` 的纯度箭头、`Ref`、`ByteBuffer` 或 `HostHandle` 的类型不是 Kan 类型。`Path[A, a, b]`、维度类型、`Path.induct`、`Path.transport` 及 `Id.to_path`／`Path.to_id` 要求载体与动机的目标为 Kan 类型，例如[运行时函数之间的路径](conformance/cases/static/reject/path-runtime-carrier.sp)静态拒绝。`Id`、`refl` 与 `Id.induct` 不要求 Kan，对[运行时函数](conformance/cases/static/accept/id-runtime-carrier.sp)照常成立。

`Id` 与 `Path` 是不同的类型族。维度投射要求路径或其他维度函数。`Id.to_path(p)` 沿 `p: a ~= b` 在族 `x => Path[A, a, x]` 中运输 `Path.refl(a)`。`Path.to_id(q)` 沿 `q: a ~~ b` 在族 `x => Id[A, a, x]` 中运输 `Id.refl(a)`。类型检查不隐式插入这两个函数。两个方向的[逐点往返](conformance/cases/static/accept/identity-path-bridges.sp)都由路径见证，不增加定义等式。

两族的 `reverse` 反转端点，`compose(p, q)` 先沿 p 再沿 q，`map(f, p)` 将纯函数 f 作用于两个端点。`Id` 版本由 `Id.transport` 导出；`Path.reverse` 和 `Path.compose` 由 `Path.transport` 导出，`Path.map(f, p)` 按 `@i => f(p@i)` 逐点计算。

声明头的 `@<u, v>` 只绑定宇宙层级，与名字后的 `[]` 和 `()` 项参数分开。引用处用 `@<...>` 实例化；省略时层级待推断，并且不会被读成维度投射。`static@<u> X = @i => x;` 时，`X@<0>` 指定层级，结果仍是路径；`X@0` 投射到端点 0；`X@<0>@1` 先定层级再投射。

`Type@<u>` 可作路径的载体。给定 `p: Int ~~ Ref[Int]`，可以[取出右端的类型](conformance/cases/static/accept/dimension-line-projection.sp)。但把 `p@i` 当作随维度变化的载体还要检查纤维，右端的 `Ref[Int]` 就不满足要求。因此不能[沿 p 在恒等类型族里做路径运输](conformance/cases/static/reject/path-non-kan-fibre.sp)。这个例子只假定 p，不构造这样的路径。

[Cartesian 内核](glue.md)以 `coe`、`hcom` 和 `Glue` 为基础，在满足闭包条件的宇宙中推导合成与等价生成的类型路径。`Type@<u>` 的形成规则本身不提供这些闭包条件。`Id.to_path`／`Path.to_id` 只转换相等证据。对任意 `p: Bool ~~ Bool`，不能仅凭两端相同就[把沿 `Path.to_id(p)` 的运输归约为恒等](conformance/cases/static/reject/path-loop-not-refl.sp)。[反身实例](conformance/cases/dynamic/ok/path-loop-transport.sp)的求值结果不增加转换规则。

固定起点 `a: A`，给定动机 `C[x: A]: (q: a ~~ x) -> Type@<v>`、基例 `d: C(Path.refl(a))` 和 `p: a ~~ b`，`Path.induct[A, a, b](C, d, p)` 具有类型 `C[b](p)`。反身情形由 `Path.induct_refl[A, a](C, d)` 见证 `Path.induct[A, a, a](C, d, Path.refl(a)) ~~ d`，一般不能用 [`Path.refl(d)`](conformance/cases/static/reject/path-induction-refl-not-defeq.sp) 代替。

对 `F: A -> Type@<v>`、`p: a ~~ b` 和 `value: F(a)`，`Path.transport(F, p, value)` 具有类型 `F(b)`。`Path.transport_refl[A, a](F, value)` 给出从 `Path.transport(F, Path.refl(a), value)` 到 `value` 的路径。即使 `F` 是常值族，转换检查也没有把这种运输全局归约到 `value` 的规则。内核的同端点 `coe` 方程见[维度规范](dimensions.md#s-boundary-scope边界的绑定与形成)。

[同伦层级](conformance/cases/static/accept/homotopy-levels.sp)是普通库级谓词。`is_contr(A)` 是依赖对 `(center: A, : (x: A) -> (center ~~ x))`，`is_prop(A)` 表示 `(x: A, y: A) -> (x ~~ y)`，`is_set(A)` 表示 `[x: A, y: A] -> is_prop(x ~~ y)`。这些路径都要求 Kan 载体。给定 `unique: is_set(A)` 和 `p, q: a ~~ b`，`Path.by_uniqueness(unique, p, q)` 构造 `p ~~ q`。[不能直接传入 `Id.is_set(A)` 的证据](conformance/cases/static/reject/id-uniqueness-as-path.sp)。`Path.refl(p)` 能见证 `p ~~ q` 的前提是两条路径[按定义相等](conformance/cases/static/reject/path-proof-relevance.sp)。

维度的结构参数约束、边界绑定和相容性、抽象检查、多维部分应用及计算规则集中定义在[结构维度规范](dimensions.md)。其中 `S-dimension-context`、`S-boundary-scope`、`S-boundary-compatible`、`S-dimension-intro`、`S-dimension-apply` 和 `D-dimension` 均已记录，尚未声明内核覆盖。维度不能作为普通值绑定、返回或保存；路径与立方体值可以。

#### S-eq-refl

`refl(a)` 与 `Id.refl(a)` 构造 `Id[A, a, a]`，`Path.refl(a)` 构造 `Path[A, a, a]`。

将 `refl(a)` 检查为 `Id[A, a, b]` 时，a 和 b 须在比较类型 A 下定义相等。将 `Path.refl(a)` 检查为 `Path[A, a, b]` 时也要求两端定义相等。本稿采用[整数的引入与消去](#s-integer-model)、函数应用、显式定义与纯局部 `let` 绑定的展开、字段投影、合法匹配和结构递归的计算规则，以及当前类型视图中的记录／元组 eta。含运行时调用的 `let` 绑定不参与定义展开。重建须逐项保留 [S-equality](#s-equality) 所定的分支与全部独立 field，包括私有 field。每项与原投影定义相等时，重建的记录或分支才可用此 eta 规则。不能由此恢复子类型额外 field。证明 field 仅有命题相等时须使用对应证据，不能把它升级为定义相等。`property` 与 `method` 不进入重建。其纯定义可以按接收者展开，不能把默认初值当作任意实例的定义。

这些规则不把任意“观察相同”、路径证明或外部定理自动登记成归约。函数 field 按该字段的值使用，不能把某个实例的函数值展开成所有实例的方程。示例证明体不替代内核验证。

#### S-equality

相等在确定的载体类型 T 下判断。`x ~= y` 对应 [`builtin.Id[T, x, y]`](#s-id)，`x ~~ y` 对应 [`builtin.Path[T, x, y]`](#s-path)。证明中的 `x ~=_T y` 是注明载体的数学记号。两种源码写法都从操作数及期望类型确定 T。若存在不同解释而无法唯一确定，须用带类型的绑定明确两侧视图或写出类型族的完整应用。

若 `S <: T` 且 x、y 在 S 下相等，则它们经 `coerce_{S <: T}` 后在 T 下也相等；T 下相等不推出 S 下相等。coercion 不修改被投影前的源值。普通记录比较 T 的全部独立 field，包括私有字段、函数和证明。归纳类型还须保留该根下的分支，并比较对应分支的全部独立 field。可见性只决定谁能使用名字，同一 T 下的相等不随调用位置变化。`property` 与 `method` 按定义从这些分量计算，不独立参与比较。父视图不比较子类型额外 field，但必须比较转换为父 field 的派生值。例如 StoredReader 只需比较 stored，Reader 则比较 read 的函数值。Unit 没有 field，所有 Unit 视图相等。两个具名结构值的相等不推出提供它们的名义类型相等。

函数 field 按普通函数值比较，代码地址和隐藏接收者的名义类型均不参与比较。`==` 按作用域解析为普通运算符，含函数 field 的记录不会因此获得一般运行时相等判定器。依赖 field 须先对齐类型。

对依赖纯函数 `f, g: (x: A) -> B(x)`，用两族各自的 `.funext` 从逐点证据构造函数相等，用 `.pointwise` 在输入 `x` 处取证据：

- `Path.funext(h)` 展开为 `@i => x => h(x)@i`，`Path.pointwise(p)(x)` 展开为 `@i => p@i(x)`。由维度和纯函数的 β、η，[两个方向的复合](conformance/cases/static/accept/funext-pointwise.sp)都与原证据定义相等。比较时须使用新鲜维度，不能[仅凭相同端点判定两条函数路径相等](conformance/cases/static/reject/funext-distinct-paths.sp)。
- `Id.funext(h)` 先用 `Id.to_path` 逐点转换，再用 `Path.funext` 构造函数路径，最后用 `Path.to_id` 得到 `f ~= g`。[该定理的展开](conformance/cases/static/accept/funext-unfolds.sp)遵循普通函数的定义归约，无需函数外延性公设。`Id.pointwise(p)(x)` 用 `Id.map` 将证明映到在 `x` 处的求值，遇到 `refl(f)` 时按定义得到 `refl(f(x))`。

该相等必须满足自反、对称、传递与合同性：接受 T 的合法观察／函数必须把 T 下相等的输入映射到结果类型下相等的输出。不能经隐藏子类型测试、向下恢复、类型反射或不一致的 coercion 重新观察父相等忽略的信息。派生成员的合同性由其定义对当前视图相等的保持给出。例如 `Flag` 只有一个私有字段 `bit: Bool`，公开属性 `enabled` 返回它。字段不同的两个 Flag 在模块内外都不能用 `refl` 判等。即使客户端能[展开两个构造函数](conformance/cases/static/reject/private-field-equality.sp)，隐藏字段名也不会使它们变成同一个值。模块外可用[导出的重建和观察定理](conformance/cases/static/accept/private-field-reconstruction.sp)。依赖替换必须保留比较类型，不能把父相等当成更精细类型中的替换证据。

#### S-record-projection

只有提供记录构造形式的普通类型或叶分支 R 可以在原始正文中[声明基础字段](syntax.md#g-record-rules)。同一视图至多一条 `as super` 或 `refines`，即使指向同一字段也[不能并写](conformance/cases/static/reject/record-field-combined.sp)。透明别名保留声明身份。

收集、实例化和特化后，直接按名字选取当前视图中公开、非擦除、不带自身层级参数的独立字段 `f: A`。允许选取[继承后仍独立的字段](conformance/cases/static/accept/record-field-bounds.sp)。A 可依赖声明参数和外部环境，不得依赖当前实例的其他字段。

- `as super = f;` 允许另有任意普通字段，不授权从 A 自动构造 R。可选注解 `as super: A = f;` 中的类型须与字段类型定义相等。
- `refines f;` 要求 f 是完整视图中唯一的非擦除独立字段。其余独立字段都须声明 `erased`，即使[已有默认值](conformance/cases/static/reject/record-extra-data.sp)也不例外。允许派生的 property 和 method。仅此声明授权[精化引入](#s-refinement-intro)，不登记 `A <: R`。

两种声明都登记 `R <: A`，转换为 `(r: R) => r.f`，并允许[基础模式](#s-refinement-pattern)。投影关系可满足泛型上界，参与传递、变型和重载的上行匹配。与定义头的继承不同，投影不引入 A 的成员、默认匹配、`as fn` 或 `as type`。普通子类型通过传递性获得上行关系，不继承基础模式或自动引入。单独持有字段不建立子类型关系。

普通关系进入 R 时，沿每条路径追踪 f。对应值必须来自源视图的独立字段，可对该值施加已核验的向上转换。归纳源逐个分支检查。不得在转换时以缺项默认值或[派生成员](conformance/cases/static/reject/record-field-forged.sp)替代基础字段。已存储字段可以有构造默认值。其他成员仍按通常规则特化。所有路径满足 [S-path-coherence](#s-path-coherence)，不按声明顺序或路径长度选择。与解释冲突时遵守 [S-interpretation](#s-interpretation)。

投影、基础模式和自动构造均须终止。沿同一种展开再次遇到同一声明时，归一化后的新实例须为上次实例的严格子项，允许逐层处理嵌套精化。未解目标和开放参数不能用来猜测下一层。

#### S-refinement

对 `A: Type@<u>` 和 `P: A -> Type@<v>`，标准记录 `builtin.Refined[A, P]` 保存 `pub field value: A` 及擦除字段 `pub erased field valid: P(value)`。用 `.value` 显式取得基础值；`.valid` 遵守 [S-erased-parameter](#s-erased-parameter)，只在类型、静态证明、擦除位置和空类型消去中使用，不在运行时保留载荷。P 可以是任意类型族，只有选择了函数族才需要在证明或类型中调用该字段，例如 `Refined[Int, x => (() -> Int)]`。需要保存运行时可读的依赖数据时，使用依赖元组 `(value: A, valid: P(value))` 或不带 `erased` 的普通记录。`Refined` 声明 `refines value;`。代入类型参数后，普通记录规则给出 `builtin.Refined[A, P] <: A` 及其投影 `r => r.value`。只有后缀 `when` 的展开需要引用标准记录的身份。

前缀 `when (C1, …, Cn)` 在当前环境中形成条件成功的证据类型。按 [S-if](#s-if) 展开同一个元组匹配，成功叶取标准库的 `Unit`，失败叶取标准库的 `Empty`。显式模式直接匹配主语，裸条件按静态类型展开默认匹配规则。所有进入类型的计算（含主语、构造头及后续条件）须纯且可证明终止。使用处的同名绑定不会捕获展开所引用的标准定义。显式模式的 `let` 和索引精化不能用于构造同一主语的其他分量。持有整组证据不会将内部名字引入外层。即使判定尚中性，`when` 与下式也定义相等。

后缀 `A when (C1, …, Cn)` 在新绑定 `self: A` 下形成同一个证据类型，再与基础值组成一层精化记录。前缀条件中的 `self` 引用已有的词法绑定。例如在方法里，`when (self.enabled)` 测试该接收者。`Unit when C` 的条件中 `self: Unit`，形成的记录有 `.value` 和 `.valid` 两个字段。`(A when C1) when C2` 形成两层，外层的 `self` 可以观察内层的 `.valid`。

给定 `b: Bool`，`h: when (b)` 要求 b 匹配 `builtin.Bool` 的默认模式 `Bool.True {}`。`when (true)` 归约为 `Unit`，`when (false)` 归约为 `Empty`。`Refined[Bool, b => when (b)]` 与 `Bool when (self)` 定义相等。[默认匹配](#s-default-match)与[类型解释](#s-interpretation)相互独立。`Bool` 没有声明类型解释，因此 `h: b` 和 `Refined[Bool, b => b]` 都会报错。

```text
when (C₁, …, Cₙ) ≡ if C₁, …, Cₙ { builtin.Unit } else { builtin.Empty } : Type@<0>
A when (C₁, …, Cₙ) ≡ builtin.Refined@<u, 0>[A, self => when (C₁, …, Cₙ)] : Type@<u>
```

当 `A : Type@<u>` 时，由 [S-universe](#s-universe) 的 `u \/ 0 = u` 得 `A when C : Type@<u>`。匹配成功时证据类型归约为 `Unit`，确定失败时归约为 `Empty`。尚不能决定的匹配保持中性。类型族直接写成 `Refined[A, P]`，`when` 不隐式调用 P。布尔同一类型 `b ~= true` 和路径类型 `b ~~ true` 均与匹配得到的证据类型有别。

固定 A 和 P 时，`value` 相等不足以使不同的 `valid` 定义相等。构造记录之间的 `Id` 时须先沿基础值的 `Id` 运输，再比较两份证据。构造记录路径时，沿基础值的路径运输后再比较证据。对于 `when`，可按同一次匹配（归纳主语用归纳依赖消去，整数字面量主语用 [S-match](#s-match) 的原语字面量消去）在两个分支分别证明证据类型满足 `builtin.Id.is_prop`。此性质不引入定义级证明无关性。`Refined.valid` 的运行时擦除由其 `erased field` 声明保证；普通记录中未标 `erased` 的字段仍保留运行时可观察的值。

#### S-condition-evidence

`if h: C` 在成功分支绑定 `h: when (C)`，在失败分支绑定 `h: when (C) -> builtin.Empty`。原条件在引入 h 之前解析。可以传递、存入记录或返回 h，只要结果类型在其使用处良构。默认匹配成功的证据描述该匹配的结果。取得被匹配记录里的证据字段须用投影或显式字段模式。

对求值一次后保存的主语 s，取 `F(v) = when (p = v)`，取普通匹配的结果族 `R(v)`。依赖消去使用动机 `M(v) = (F(v) -> F(s)) -> (F(s) -> F(v)) -> R(v)`。匹配臂按该臂中的 v 检查结果。对 `M(s)` 的结果依次应用两个恒等函数，得到 `R(s)`。在成功叶，前向函数作用于 `()` 得到 `F(s)`。在失败叶，反向函数给出 `F(s) -> Empty`。嵌套模式按实际决策树消去到能确定该模式成败的叶，原语整数字面量使用 [S-match](#s-match) 的残余消去。反证可以应用于同条件的正证据，得到可用空匹配消去的 `Empty`。要以它证明另一个判定（例如普通函数 `not` 的结果），还需相应的证据转换。

对 `if h: (C1, …, Cn)`，s 是整个元组。任何分量都可以包含运行时调用；具名和匿名形式均先保存一次完整主语。成功臂可用整组证据及各分量的成功事实，公共 `else` 只得到整组反证，不得到成功模式绑定或某一分量的反证。纯局部别名在两臂中仍与原判定定义相等；[同组的运行时调用](conformance/cases/static/accept/named-condition-effects.sp)不改变纯分量的定义相等。运行时调用本身不能替换保存的结果，也不能把证据用于另一次调用。

`match s { p₁ => …, p₂ => …, _ => … }` 按源码顺序为第 i 臂提供 `when (pᵢ = s)` 及每个 j < i 且无守卫的臂的 `when (pⱼ = s) -> Empty`。守卫成功时，本臂正文还能使用相应的[条件证据](conformance/cases/dynamic/ok/match-when.sp)。带守卫的臂失败不蕴含其模式失败，也[不向下一臂提供守卫证据](conformance/cases/static/reject/guard-evidence.sp)。反证关闭于相应模式的局部绑定之上。兜底中可用 `_` 作为证据实参取得先前无守卫臂的模式反证。所有证据须从该静态视图的合法匹配导出。

目标和稳定主语确定后，按下列顺序搜索。仅为条件证据、相应反证和显式声明 `cases {}` 的类型（包括 `builtin.Empty`）搜索证明，透明展开后具有同一 `Unit` / `Empty` 决策树的类型适用相同规则。对未知 `P(x)` 或一般数据不进行这项搜索。内核按普通项检查每个结果。

1. 目标定义归约到标准 `Unit` 时取 `()`。否则先查类型直接吻合的函数参数、局部绑定和当前分支事实。没有解时才查直接字段证据。两层分别按 [S-eq-refl](#s-eq-refl) 比较类型和主语。填充普通（非擦除）目标位置时，不得选用 `erased` 绑定或 `erased field`；填充 `erased` 参数或 `erased field` 目标位置时，普通与 `erased` 证据均可选用。
   - 只从目标判定中实际使用的项出发，含已插入的投影。展开透明定义和纯别名，消去无用绑定，保留稳定投影 `r.f` 的来源，连续投影逐层记录。不得反向搜索所有满足 `r.f ≡ x` 的记录。
   - 对 r 的静态视图实例化参数，以新鲜变量表示独立字段。其他公开独立字段 h 的证据类型须自由出现 f，再以实际投影实例化并核验 `r.h`。不求值派生成员或递归搜索候选内部。只有本次请求取得的候选可参与后续组合。例如 `p.raw` 可引出 [`p.ok`](conformance/cases/static/accept/record-proof-source.sp)，[无关参数](conformance/cases/static/reject/record-unrelated-proof.sp)不能贡献证据。
2. 缺少直接证据时，可将独立条件的正证据按分量顺序组合，或从元组成功证据中取出在目标作用域内独立良构的分量。分量必须引用同一稳定主语或它的投影。一个组的反证不能拆为各项反证。
3. 若透明定义展开为以元组匹配选择标准 `true`、`false` 的 Bool 测试，可用同一决策树在该测试的正证据与元组正证据之间转换。例如 `byte_range(x)` 的两个比较分别成功时可补出 `when (byte_range(x))`。[普通布尔消去的组合与提取](conformance/cases/static/accept/refinement-evidence-combinators.sp)展示对应证明项。对偶地，若测试展开为 `if C { false } else { true }`（如 `Int.is_nonzero`、`Bool` 取反和预设 `!=`），其正证据与 C 的反证 `when (C) -> Empty` 双向转换，其反证与 C 的正证据双向转换。对闭整数字面量 k，`Int.same(y, k)`（含预设 `y == k` 及定义相等的透明展开）的正证据、反证分别与字面量模式 `k = y` 的正证据、反证互转，这组转换由 `Int.same` 的计算方程与 [S-match](#s-match) 的字面量消去导出，作为证明函数提供，不登记为定义相等。
4. 目标为 `Empty` 时，可将已知反证应用于同条件的正证据。每一步只使用目标及局部证据中出现的有限条件结构。展开透明定义遵守纯性与终止性，拆分只访问已有组，组合只构造目标的子式，同一目标和候选组合不重复尝试。算术蕴含或新的领域定理通过显式引理提供。
5. 同一层按稳定顺序选取首个可用证明。直接证据中，先按声明次序查看未被遮蔽的参数和局部绑定，再按引入次序查看分支事实；字段按目标中投影来源的出现次序及各视图的字段声明次序查看。组合时各分量仍优先直接证据，再做提取和转换；矛盾优先使用显式反证。多个候选不使程序非法，未用证明可由 lint 提醒。调用者可传具名证据或显式构造 `.valid`。[选择首项](conformance/cases/static/accept/refinement-evidence-order.sp) 不使不同证明定义相等；组合、提取和转换均生成证明项，不将逻辑等价登记为定义相等。

在 [S-integer-model](#s-integer-model) 下，`Int.succ_nonneg`、`Int.succ_lt_succ` 和 `Int.add_one_le_of_lt` 是带证明体的函数。搜索不会自动调用它们。显式调用 `Int.nonzero_of_pos` 可把正数证据转换为非零证据；检查器不从正数条件自动补齐除法的前提。[字节自增](conformance/cases/dynamic/ok/byte-successor.sp)先从 `x.valid` 取出 `x.value >= 0`，显式调用前两个引理。第二个引理的上界 `255 + 1` 定义归约到 `256`，两份局部证据可组合成结果的 `valid`。只有原范围、给出[较弱的上界](conformance/cases/static/reject/byte-successor-weak-bound.sp)或[另一个值的上界](conformance/cases/static/reject/byte-successor-other-subject.sp)均不足以完成检查。对中性的 i、n，`when (i < n)` 与 `when (i + 1 <= n)` 也不能[直接互换](conformance/cases/static/reject/integer-neutral-bound.sp)。

经过函数边界后，组合证明可以重新消去纯且可证终止的条件。原控制流仍先保存完整主语。生成的类型或证明只能引用运行时计算的稳定结果，不能重跑原调用、提前进入未选分支或假定证据一定擦除。

#### S-refinement-intro

先进行普通名字解析、位置解释和统一。期望未知时保留源类型。已经满足目标 R 的项保留全部字段和证据，其次使用已核验的向上转换。出现歧义或路径冲突时直接报错。仅在两者均不适用且已确定的 R 自己声明 `refines f;` 时，将源项 t 按以下步骤展开为普通记录构造。不得试构造来猜测泛型实参、公共类型或[重载候选](#s-overload)。显式构造仍按 [S-case-ctor](#s-case-ctor) 检查，不能借此补漏。

1. 核验使用处有权提供全部独立字段。擦除不改变私有字段的可见性。按 f 的已知类型 A 检查 t，包括向[列表字面量和未标参的 lambda](conformance/cases/static/accept/record-refinement-context.sp)传递期望类型。只有这个已有输入能按确定的内层目标递归引入。
2. 将检查后的基础值填入 f，其余每个独立字段各生成一个新鲜的 [`_`](#s-holes)，[不使用字段默认值](conformance/cases/static/reject/record-witness-default.sp)。例如 `Refined[A, P]` 展开为 `Refined[A, P] { value: t, valid: _ }`。派生成员和容器侧成员不产生构造参数。
3. 按依赖顺序代入已知项，按 [S-condition-evidence](#s-condition-evidence) 补齐证据。未解字段不能充当证据，不枚举记录、函数、转换链或同类型的局部数据。证明候选按上述顺序选择。缺解或循环时指出字段和实例化后的目标。一般中性的 `P(t)` 要显式提供见证。最后以完整项复核类型、纯度、终止性、安全和擦除要求。

构造后投影得到传入的基础值。反过来，先投影再引入可能[优先采用局部证据](conformance/cases/static/accept/record-witness-priority.sp)，所得记录[不一定与原项定义相等](conformance/cases/static/reject/record-reintroduced-witness.sp)。[具名转换函数](conformance/cases/static/accept/record-explicit-construction.sp)不会参与自动引入。例如 [Digit](conformance/cases/dynamic/ok/record-projections.sp) 用 `decimal` 选择默认进制，[Packed](conformance/cases/static/accept/record-dependent-input.sp) 用 `pack` 推断依赖字段的载体。

例如将 `b: Int when (self >= 0, self < 256)` 返回为 `Int when self >= 0` 时，投影 `b.value`，从 `b.valid` 得到同一整数的第一项证据，再构造目标记录。该检查依赖具体的目标和证据，不向子类型关系登记两个谓词间的蕴含。显式嵌套投影到内层精化时直接返回该层，保留其原有证据。

#### S-refinement-pattern

在每个模式位置展开透明别名。若当前静态类型 R 直接声明 `as super = f;` 或 `refines f;`，按以下顺序处理模式。分组不改变选择。

1. `_` 和 `let x` 作用于整个 R。显式指向当前 R 的记录模式（包括别名和省略可推断参数的写法）优先按原记录检查。字段有误时直接报错。
2. 其他数字、元组和构造模式 p 按 `R { f: p, ... }` 检查。在 f 的静态类型下递归检查 p。普通父关系不授权这种展开。
3. 按源码顺序做[覆盖检查](#s-refinement-coverage)。只观察字段 f，不重跑条件，不继承其默认匹配。

因此自定义精化类型 `Octet = Int when (0 <= self, self < 256)` 的列表匹配 `List[Octet].Item { value: 47, rest: _ }` 只在元素位置展开为 `Octet { value: 47, valid: _ }`。换成 `value: let b` 时 b 保持 `Octet`。显式 `if 47 = b` 与 `Octet when (47 = self)` 使用相同的观察。`builtin.Byte` 现为机器类型 `numeric.U8`，不再是精化记录，直接用 `47u8` 模式匹配。

#### S-refinement-coverage

先按 [S-match](#s-match) 检查展开后的模式。对每个缺口，代入分支已知的构造子、字段、索引及字面量残余事实。若当前模式绑定或已拆开的记录上可合法取得的直接独立字段 h 的类型定义归约为显式无构造子的类型（如 `builtin.Empty` 或[自定义空类型](conformance/cases/static/accept/empty-field-coverage.sp)），则可补入 `match h {}`。此规则适用于[普通记录](conformance/cases/static/accept/record-dependent-input.sp)，无需声明投影或构造。不得取用无关记录的字段。已有臂优先顺序不变。

例如 [非空列表](conformance/cases/static/accept/refinement-coverage.sp) 的 `Item` 臂已经覆盖所有非空情形。剩下的 `End` 使条件匹配确定失败，故可用存储的空类型证据消去该分支。所有缺口都必须分别排除。若证据类型仍然中性、归约为 `Unit` 或只是可以证明与 `Empty` 等价，此规则均不能排除该情形。不得凭条件文字推断整数范围，也不得靠运行时断言补齐覆盖。

### S-erased-parameter

`erased` 在可调用签名与实例字段中承诺该参数或字段的运行时数量为 0。普通参数与普通字段没有这项承诺。显式与隐式分组决定怎样提供实参，和这项承诺相互独立。[声明处的推断警告](#s-implicit-parameter)同样适用于 `erased` 参数。调用和构造处仍须[给出](conformance/cases/static/accept/erased-not-inferable.sp)或推断出完整实参。标记可以用于函数、方法、函数类型、lambda 的项参数以及实例 `field`（写作 `erased field` 或 `pub erased field`）。独立归属判断的量词、静态纯度参数、`property`、`method`、`fn`、`static` 与名义类型参数不接受该标记。

完成[完整项检查](#s-erasure)后，按绑定身份检查每个定义、每个分支与每个记录构造与投影，包括没有调用者的定义。检查在可达性分析、特化和自动擦除之前进行。不能证明以下限制成立时拒绝定义。

- 可在类型、索引、定义相等和纯静态证明中引用已擦除绑定，也可以直接转发到另一个有 `erased` 承诺的参数或 `erased field`（例如将 `erased ok: when (Int.is_nonzero(y))` 填入 `Int.NonZero` 的 `Refined.valid`）。位于显式 `erased` 实参或 `erased field` 初值位置且已证纯、全定义的计算不产生运行时求值，允许在其内部调用普通纯全函数转换擦除证据（如 `Id.reverse(c.eq)`）。运行时的实参和字段初值须按 [D-erasure](#d-erasure) 在运行时求值，其执行过程不得读取擦除绑定。
- 在满足 [S-safety](#s-safety) 的程序中，允许对类型为 `builtin.Empty` 的擦除绑定执行零分支空消去 `match bad {}`（包括 [S-refinement-coverage](#s-refinement-coverage) 从 `erased field` 补出的不可达臂）。
- 投影 `r.f` 或模式绑定 `R { f: let h, ... }` 读取 `erased field` 时，所得结果和模式绑定自动继承 `erased` 约束。禁止返回擦除值的运行时结果、用它做带臂分支选择、存入普通（非擦除）字段、捕获为运行时环境、作为函数调用，或传给[没有承诺的回调](conformance/cases/static/reject/erased-ordinary-callback.sp)。即使已知某个实现没有读取普通参数或字段，也不能依赖优化结果通过检查。需要运行时输入的消去和运输同样受限。
- 原语或外部实现须满足公开的擦除承诺。

逐层比较函数类型时，每组参数的标记按位置一致，之后再检查参数和结果的变型、依赖代入与调用纯度。该规则同样适用于[成员特化](conformance/cases/static/accept/erased-method.sp)、回调和逃逸闭包。按期望函数类型检查 lambda 时可继承未写出的标记，仍须检查主体。不能凭实现推断出的数量将[已有普通函数值](conformance/cases/static/reject/erased-callback-mismatch.sp)改作带承诺的回调。实例字段的继承与特化遵守 [S-member-specialization](#s-member-specialization)：普通父字段不得由 `erased field` 满足。标记不改变逻辑实参、字段相等或定义归约。

### S-erasure

[显式承诺](#s-erased-parameter)检查通过后，自动擦除按具体实现分析未标注的输入、字段和捕获。对同一份已检查的程序，调用者能否省略实参由 [S-generic-inference](#s-generic-inference) 决定，实参的求值由 [D-erasure](#d-erasure) 约束。

先完成名字解析、隐式实参补全、证据合成和展开，按完整项检查类型、纯度、终止性及所有证明义务。分析对象包含默认值、接收者、派生成员、解释、父视图转换和依赖匹配引入的项。不能借擦除接受[未解洞](conformance/cases/static/reject/erasure-hole.sp)、[缺失的证据](conformance/cases/static/reject/erasure-missing-evidence.sp)、[未声明的运行时调用](conformance/cases/static/reject/erasure-undeclared-effect.sp)或[可能发散的纯函数](conformance/cases/static/reject/erasure-diverge.sp)。

#### 运行时需求

对展开后核心程序中的每个绑定、字段和捕获位置记录数量 `q ∈ {0, ω}`。0 表示运行时可省去该值的载荷，ω 表示运行时需要它，允许重复使用。另记录计算是否必须执行。需要结果必然要求执行产生它的计算，反方向不成立。

以选定入口的结果和要求生成代码的导出为起点。在每个可执行的块中，按 [D-erasure](#d-erasure) 保留不能安全省略的计算。按下列规则反向传播需求，直到不再增加。只由类型形成、定义相等或静态证明检查使用的位置不产生运行时需求。

| 已有需求 | 必须保留的依赖 |
| --- | --- |
| 读取一个值 | 其绑定和产生它的计算 |
| 执行一次调用 | 被调用者及其调用层。直接调用的形参为 ω 时才需要对应实参的值 |
| 需要直接调用的结果 | 被调定义的返回值 |
| 执行分支选择或匹配 | 判别所需的主语、标签和模式数据。向可能到达的分支传播执行与结果需求 |
| 保留闭包 | 可被调用的函数体和体内有运行时需求的捕获。构造时不执行函数体 |
| 读取字段或匹配其内容 | 接收者及相应布局的字段。保留该布局的构造时也保留此字段的初值 |
| 执行运行时调用、未知回调或未给出更精确契约的原语 | 保留无擦除承诺的输入及执行所需的值。已核验的 `erased` 位置不产生载荷需求 |

按绑定身份求 `0 < ω` 上满足这些约束的最小不动点。已知调用边只在调用需要执行时传播形参需求。例如 [forward](conformance/cases/dynamic/ok/erasure-forwarding.sp) 把 y 传给 first 的 b，b 无运行时读取，因此 y 和 b 都可擦除。递归组内只相互转发而没有其他读取的环也不会自行产生需求。可以用工作队列实现，同一位置至多从 0 提升到 ω 一次。

#### 逻辑项与接口

- 自动推断出的数量附着在核心程序上，不进入源码函数类型、定义相等、子类型或隐式解释的选择。保留完整逻辑项、索引与公设依赖。相同运行时布局不推出[记录相等](conformance/cases/static/reject/erasure-logical-equality.sp)。[公设](#s-axiom)没有运行时实现。[只传到无运行时需求的位置](conformance/cases/dynamic/ok/erasure-logical-axiom.sp)时不读取其值，仍可能读取公设值时拒绝生成可执行代码。
- `Type`、`when`、`Id`、`Path`、`Id.is_prop` 或字段名本身都不授权擦除。未标 `erased` 的普通字段仍保留其[可观察内容](conformance/cases/dynamic/ok/refinement-witness.sp)；标明 `erased field` 的字段（包括 `builtin.Refined.valid`）则由声明保证运行时数量为 0。运行时的相等消去和运输保留其所需输入，除非已有保持行为的专门计算规则。零分支空消去与不可达分支的排除依据仍须满足 [S-safety](#s-safety)。
- 已知目标可同时精简形参和调用点。相同函数类型的不同实现可以有不同的内部数量。函数值逃逸或目标未知时，统一调用约定按声明省去 `erased` 输入，保守保留其余输入。特化或适配必须维持这个公开接口。所有参数都可擦除时仍保留调用这一层。
- 独立编译时，已声明 `erased field` 的字段保证按 0 擦除；其余外部可以读取的普通字段、未封闭的布局和无更精确约定的导出接口按 ω 处理。只有所有构造、投影、模式、捕获、父视图和外部消费者对布局的要求都已知时，才可省去未标注字段的相应载荷。未知用途不能按 0 处理。

## 动态语义

求值以通过静态检查为前提。可变单元见 [D-ref](#d-ref)。求值环境绑定已求值的闭项。执行结果块时，按顺序求值局部 `let` 的初值并扩展当前环境，遇到 `e;` 则求值一次并丢弃其结果。最后求值块末尾的结果表达式，没有末尾表达式时返回 `()`。块外不能按名字引用这些局部绑定。`static` 表示容器侧纯声明，单凭这个关键字不要求初值在编译期求值。

### D-builtin-mltt

在项已按其类型检查后，函数应用按 β 代入，依赖对按构造分量投影，归纳消去器在公开构造子上计算到相应分支。Nat 的后继分支附带前驱的归纳结果，`Option.induct` 的 `Some` 分支接收载荷，`List.induct` 的 Item 分支接收首项、原尾部和尾部的归纳结果，`WellFoundedTree.induct` 的 `Node` 分支附带逐个子树的归纳结果。空类型没有构造子计算式。在已知类型上，[纯函数](#s-purity)、元组和 Unit 分别满足相应的 η。`builtin.Id.induct(C, base, Id.refl(a))` 定义归约为 `base`。当证据是未求值的自由变量时，`Id.induct` 保持中性。

### D-lit

整数与字符串字面量求值为自身。标准的 `true` 和 `false` 分别求值为 `Bool.True {}` 和 `Bool.False {}`，没有第二套布尔值。[文法预设](grammar/prelude.sp)选定的 `Int.negate`、`Int.add`、`Int.subtract`、`Int.multiply` 按数学整数计算，不发生定宽溢出；`Int.abs(x)` 为 `x < 0` 时取 `-x`、否则取 `x`，`Int.to_nat(x)` 对 `x >= 0` 返回 `Option.Some`、负数返回 `Option.None`。`Nat.plus` 与 `Nat.multiply` 对第二个输入做归纳。两种数值的相等判定均按双向非严格比较计算。其余数字字面量、有理数、标量与定宽机器整数的计算规则见 [D-numeric-literals](#d-numeric-literals)、[D-rational](#d-rational)、[D-scalar](#d-scalar) 与 [D-machine-int](#d-machine-int)。

`builtin.Str.same(x, y)` 是输入为两个 `Str`、返回 `Bool` 的纯全原语。对已解码的闭字符串，长度相同且每个位置的 Unicode 标量值都相同时返回 `true`，否则返回 `false`。不进行规范化和大小写折叠。定义归约采用相同规则，对中性输入保留原语应用。预设 `!=` 分别对各目标类型的 `same` 结果取布尔反。

闭整数按 [S-integer-model](#s-integer-model) 与其唯一的 P 或 N 形式定义相等，预设负号作用于零仍得零。字面量匹配按同一数学值判断，保留 [S-match](#s-match) 的覆盖规则。加法和比较按 [D-app](#d-app) 先左后右各求值一次，[反向比较](conformance/cases/dynamic/ok/integer-evaluation-order.sp)只交换已保存的实参。两次相同的运行时调用产生[不同的稳定主语](conformance/cases/static/reject/byte-successor-repeated-read.sp)。允许用紧凑的大整数表示和闭项快速计算，结果须与结构归约一致，不能据此增加开放项的等式。

对通过 [S-integer-division](#s-integer-division) 的调用，按 [D-app](#d-app) 从左到右各求值一次。令 x 为被除数、y 为除数的基础整数。取唯一满足 `x = y * q + r` 且 `0 ≤ r < abs(y)` 的整数对。`Int.divide` 返回 q，`Int.remainder` 返回 r。定义归约与运行时使用同一规则。例如 [负数与大整数](conformance/cases/dynamic/ok/integer-division.sp) 中，`-7 / 3` 得到 `-3`，`-7 % 3` 得到 `2`，`7 / (-3)` 得到 `-2`。除数为零没有归约规则。

### D-numeric-literals

所有数字字面量忽略下划线 `_`。无后缀整数（十进制与 `0x`/`0o`/`0b`）按对应基数求值为精确数学整数 `Int`。无后缀十进制小数 `a.b` 与科学记数法 `m × 10^k` 求值为精确有理数 `Rat`（按 [D-rational](#d-rational) 约分为唯一规范形式）。

带整数后缀 `u8`..`u64`、`i8`..`i64` 的字面量求值为精确整数落在该类型的表示范围内（含紧邻合法负号组合得到的负值）。带 `f32`/`f64` 后缀的字面量先求得精确十进制有理数（紧邻负号按取反符号处理，保留 `-0.0f32` 与 `-0.0f64`），再对该精确值执行**单次** IEEE 754 最近偶数舍入得到目标宽度浮点值（溢出的正/负值分别舍入到 `+Inf`/`-Inf`，支持次正规数，非零数下溢到零保留符号）。

### D-rational

每个 `Rat` 值由规范既约有理对 `(p, q)` 唯一表示，其中 `p, q ∈ ℤ`、`q > 0`、`gcd(|p|, q) = 1`，零表示为 `(0, 1)`。

- `Rat.of_int(n)` 得到 `(n, 1)`；`Rat.of_pair(num, den)` 取精确商并约分且将分母符号并入分子。`numerator` 与 `denominator` 分别返回规范的 `p` 与 `q`。
- `add`、`negate`、`subtract`、`multiply` 与 `divide(x, y: Rat.NonZero)` 计算精确数学和、负、差、积与商并恢复规范约分形式。
- `le`、`lt`、`ge`、`gt`、`same` 按精确有理序与相等比较；`is_nonzero(x)` 当且仅当 `p != 0` 返回 `true`。
- `floor(x)` 返回满足 `k ≤ x` 的最大整数 `k`（向 `-∞` 取整）；`ceil(x)` 返回满足 `x ≤ k` 的最小整数 `k`（向 `+∞` 取整）；`trunc(x)` 返回向 `0` 截断的整数（`p >= 0` 取 `floor`，`p < 0` 取 `ceil`）。

### D-scalar

`Scalar` 表示范围 `[0, 0xD7FF]` ∪ `[0xE000, 0x10FFFF]` 内的 Unicode 标量值。`to_int` 与 `to_u32` 返回其无符号标量码点值。`try_from_int` 与 `try_from_u32` 在输入落入上述有效区间时返回 `Option.Some`，在代理区 `[0xD800, 0xDFFF]` 或范围外时返回 `Option.None`。`same`、`le`、`lt`、`ge`、`gt` 按码点整数值比较。

`Str.scalars(text: Str) -> List[Scalar]` 按原顺序给出每个 Unicode 标量（保留 NUL、组合字符且不做规范化）。`Str.from_scalars(xs: List[Scalar]) -> Str` 按原顺序拼回 `Str`，不做任何替换、过滤或规范化；两者的复合构成定义双向恒等。例如 `"中"` 的标量列表对应 `[20013]`，见[标量与字节案例](conformance/cases/dynamic/ok/scalar-utf8.sp)。

### D-machine-int

设宽度 `w ∈ {8, 16, 32, 64}`。无符号 `U<W>` 的表示范围为 `[0, 2^w - 1]`（`min = 0`、`max = 2^w - 1`）；有符号 `I<W>` 的表示范围为 `[-2^(w-1), 2^(w-1) - 1]`（`min = -2^(w-1)`、`max = 2^(w-1) - 1`）。每次调用按 [D-app](#d-app) 从左到右求值各实参一次。

- **与 `Int` 互转及拓宽**：`to_int(x)` 返回精确数学整数；`from_int_sat(n)` 将 `n` 钳位至 `[min, max]`；`from_int_wrap(n)` 返回唯一与 `n` 模 `2^w` 同余且落在 `[min, max]` 内的值；`try_from_int(n)` 当 `n` 在 `[min, max]` 内返回 `Option.Some`，否则返回 `Option.None`。无符号拓宽 `from_u8` 等与有符号拓宽 `from_i8`、`from_u8` 等保值不变。同宽 `from_signed_bits`／`to_signed_bits` 及 `from_unsigned_bits`／`to_unsigned_bits` 按 `w` 位二补码无符号模 `2^w` 与有符号模 `2^w` 同余类互转。
- **饱和、回绕与受检算术**：对二元运算 `op ∈ {add, subtract, multiply}` 令精确整数结果 `r = x op_ℤ y`：`op_sat` 返回 `from_int_sat(r)`；`op_wrap` 返回 `from_int_wrap(r)`；`op_checked` 返回 `try_from_int(r)`。有符号 `negate_sat(x)` 返回 `from_int_sat(-x)`（故 `negate_sat(min) = max`），`negate_wrap(x)` 返回 `from_int_wrap(-x)`（故 `negate_wrap(min) = min`），`negate_checked(x)` 返回 `try_from_int(-x)`（故 `negate_checked(min) = Option.None`）。
- **除法与余数**：
  - 无符号 `divide(x, y: NonZero)` 返回 `⌊x / y⌋`，`remainder(x, y: NonZero)` 返回 `x mod y ∈ [0, y - 1]`；`*_checked` 在 `y == 0` 时返回 `Option.None`，否则返回 `Option.Some`。
  - 有符号除法与余数向 `0` 截断（除 `x = min, y = -1` 外，商 `q = trunc(x / y)` 且余数 `r = x - y * q` 保持被除数符号）。`divide_sat(min, -1) = max`，`divide_wrap(min, -1) = min`，`divide_checked(min, -1) = Option.None` 且 `divide_checked(x, 0) = Option.None`。`remainder(min, -1) = 0`，`remainder_checked(x, 0) = Option.None`。
- **位运算与字节序**：全部在 `w` 位二补码位模式上总定义。`bit_and`、`bit_or`、`bit_xor`、`bit_not` 逐位计算。`shl(x, k)` 按无符号 `k: U8` 逻辑左移补零（`k >= w` 得 `0`）；无符号 `shr(x, k)` 逻辑右移补零（`k >= w` 得 `0`）；有符号 `shr(x, k)` 算术右移填符号位（`k >= w` 时非负数得 `0`、负数得 `-1`）。`rotate_left(x, k)` 与 `rotate_right(x, k)` 按 `k % w` 循环移位。`count_ones` 统计置位位数；`leading_zeros` 与 `trailing_zeros` 在全零输入上均返回 `w`（`U8`）。`U16`、`U32`、`U64` 的 `to_le_bytes`／`to_be_bytes` 返回长度为 `w / 8` 的 `List[U8]`，`from_le_bytes`／`from_be_bytes` 仅当输入长度恰为 `w / 8` 时返回 `Option.Some`，否则返回 `Option.None`。
- **比较**：`same`、`le`、`lt`、`ge`、`gt` 按各自数学数值全序比较。

### D-float

按 [D-app](#d-app) 从左到右各求值一次。浮点值由全部 w 位确定，从高到低依次为符号位 s、指数 e 和 t 位尾数 f。下表中的十六进制仅表示位模式。

| 类型 | w | 指数位数 | t | 指数偏置 b | 规范静默 NaN |
| --- | --- | --- | --- | --- | --- |
| `F32` | 32 | 8 | 23 | 127 | `0x7fc00000` |
| `F64` | 64 | 11 | 52 | 1023 | `0x7ff8000000000000` |

指数全为一时，f 为零表示带符号无穷，其余均为 NaN。e 为零时，数值为 `(-1)^s × (f / 2^t) × 2^(1-b)`，包括带符号零及次正规数。其余数值为 `(-1)^s × (1 + f / 2^t) × 2^(e-b)`。

**位模式、分类与比较。** `from_bits` 接受对应宽度的 `U32` 或 `U64` 位模式，无需对 `Int` 取余；`bits` 返回该 `U32` 或 `U64` 模式；`negate(x)` 只翻转符号位，`abs(x)` 清除符号位，`copysign(x, sign)` 用 `sign` 的符号位替换 `x` 的符号位。上述位与符号操作[均保留 NaN 的尾数](conformance/cases/dynamic/ok/float-bits.sp)，包括信号 NaN。`same`、`lt`、`le`、`gt`、`ge` 按数值分别判断相等、小于、小于等于、大于、大于等于，负无穷最小，正无穷最大，两个零相等。任一输入为 NaN 时五者都返回 `false`。`is_finite` 只在输入为无穷或 NaN 时返回 `false`；`is_nan` 仅对 NaN 返回 `true`；`is_infinite` 仅对正负无穷返回 `true`。`min_num` 与 `max_num` 遵守 IEEE 754-2019 `minimumNumber`/`maximumNumber`：任一侧非 NaN 而另一侧为 NaN 时返回非 NaN 操作数；两侧均为 NaN 时返回规范静默 NaN；`min_num(-0.0, +0.0) = -0.0` 且 `max_num(-0.0, +0.0) = +0.0`。

**舍入与转换。** `from_int` 与 `from_rat` 从任意精度整数或有理数直接舍入，精确零得到正零。`F64.from_f32` 精确拓宽，`F32.from_f64` 舍入到窄格式。`from_rat_down(r)` 返回不大于精确有理数 `r` 的最大可表示 `F32`/`F64`（`r == 0` 得 `+0.0`，正上溢取有限极大值，负下溢取 `-Inf`）；`from_rat_up(r)` 返回不小于 `r` 的最小可表示值（`r == 0` 得 `+0.0`，正上溢取 `+Inf`，负下溢取负有限极小值）。`to_rat(x)` 对有限值返回 `Option.Some` 包装的精确规范有理数（`+0.0` 与 `-0.0` 均得 `0`），对无穷和 NaN 返回 `Option.None`。`to_int_trunc(x)` 对有限值返回向零截断整数 `Option.Some(Rat.trunc(r))`，对无穷和 NaN 返回 `Option.None`。转换保留无穷和零的符号。上述最近舍入转换及下述算术对精确结果只做[一次目标格式舍入](conformance/cases/dynamic/ok/float-rounding.sp)，取最近值，等距时取有效数最低位为零的一端。绝对值达到最大有限值加上该处间距的一半时溢出为同号无穷。保留次正规数，非零结果舍入到零时保留符号。不得因宿主舍入模式、额外精度、融合或重排改变结果。跨宽度转换、算术和相邻值操作的任一输入为 NaN 或运算无效时，结果均为目标格式的规范静默 NaN，不触发异常。

**算术。** `add`、`subtract`、`multiply`、`divide`、`sqrt` 分别计算和、差、积、商与非负平方根。以下规则确定[特殊输入和结果的符号](conformance/cases/dynamic/ok/float-arithmetic.sp)。

- 减法按加上右操作数的相反数计算。相反的无穷相加无效，其余含无穷的加法返回该无穷。精确和为零时，两个负零相加得到负零，其余得到正零。
- 零乘无穷、零除以零、无穷除以无穷无效。其余乘除法的结果符号位为输入符号位的异或。乘数含无穷、被除数为无穷或除数为零时得到无穷。有限数除以无穷得到带符号零。
- 平方根保留两个零和正无穷，负数（包括负无穷）开平方无效。

**相邻值。** `next_up`、`next_down` 分别返回严格更大、严格更小的[相邻可表示值](conformance/cases/dynamic/ok/float-neighbors.sp)。正无穷向上、负无穷向下保持自身，反向得到同号最大绝对值有限数。任一零向上得到最小正次正规数，向下得到绝对值最小的负次正规数。从次正规数走到零时保留原符号。

**定向转换。** 对非 NaN 的 `x: F64`，`F32.from_f64_down(x)` 取不大于 x 的最大 `F32`，`F32.from_f64_up(x)` 取不小于 x 的最小 `F32`。输入为零时两者都保留原符号。令 `y = F32.from_f64(x)`，`z = F64.from_f32(y)`。向下转换仅在 `F64.lt(x, z)` 时返回 `F32.next_down(y)`，向上转换仅在 `F64.lt(z, x)` 时返回 `F32.next_up(y)`，其余返回 y。因此[有限数超出窄格式范围](conformance/cases/dynamic/ok/float-narrow.sp)时一端为有限极值，另一端为无穷。NaN 的两次比较都为假，两种转换均返回规范静默 NaN。[相邻值修正的证明](../proofs/Arithmetic/DirectedRounding.agda)假定最近舍入保序且保持可表示值，排除 NaN。

### D-list-literals

元素类型 A 确定后，列表在进入内核检查前展开为标准构造项；下式的省略号是规范元记号，不是源码展开运算符：

```text
[]             ↦ List[A].Empty {}
[e1, ..., en]  ↦ List[A].Item { value: e1, rest: [e2, ..., en] }  (n ≥ 1)
```

递归展开尾部，保持元素在结果中的次序，每个元素表达式恰出现一次。展开后使用普通构造项的检查、求值与归约规则，字面量不另设计算公理。空列表没有元素求值；`[f(x)]` 的展开只包含一次 `f(x)`，不能因语法糖额外调用它。运行层的纯度约束仍由相应规则负责，字面量不授予在纯证明求值中执行宿主操作的能力。

### D-array

令 `a = Array.from_list[A](xs)`。若 xs 依次包含 n 个元素，则 `a.length` 为 n，重复元素也计入长度。`a.get_or(i, d)` 在 `0 ≤ i < n` 时返回从零编号的第 i 个元素，否则返回 d。下标按数学整数解释，不截断或回绕。该规律只约束 `from_list` 的结果，不约束自行构造的记录。

[运行时取值](conformance/cases/dynamic/ok/array-lookup.sp)按 [D-app](#d-app) 求值实参，命中时也求值备用值。存储表示不影响元素次序、闭包捕获或求值次数。

### D-ref

`Ref.new(initial)` 先求值 `initial` 一次，在运行时存储中分配一个独立的可变单元，写入该值并返回指向该单元的句柄。不同次 `Ref.new` 分配的单元彼此独立，修改其中一个不影响另一个。

`Ref.get(cell)` 先求值 `cell` 一次，返回该单元当前保存的值。`Ref.set(cell, value)` 先从左到右依次求值 `cell` 和 `value` 各一次，用 `value` 替换该单元当前保存的值，并返回 `()`。同一单元被多次传入或由多个闭包共享时，所有读写按实际求值顺序共享该状态。见[可变单元示例](conformance/cases/dynamic/ok/ref-basic.sp)。

### D-byte-buffer

每次调用按 [D-app](#d-app) 从左到右求值各实参一次。缓冲区的所有别名共享同一状态，包括闭包捕获的别名。以下操作按实际调用顺序生效。

- `ByteBuffer.new(n)` 成功时返回 `Option.Some`，其中是含 n 个零字节的独立缓冲区。负长度、目标无法表示的容量或可报告的存储预留失败返回 `Option.None`。长度可以为零。`ByteBuffer.length(b)` 始终返回 b 创建时的长度。
- `ByteBuffer.read_u8(b, i)` 读取偏移 `i` 处的单个 `Byte`；`ByteBuffer.write_u8(b, i, x)` 在偏移 `i` 处写入单个 `Byte`；`ByteBuffer.write(b, i, xs)` 从偏移 `i` 开始按顺序写入 `xs` 中的全部字节。
- 定宽读写 `read_{u16,u32,u64,f32,f64}_{le,be}` 与 `write_{u16,u32,u64,f32,f64}_{le,be}` 分别按小端序（`le`）或大端序（`be`）从偏移 `i` 开始读写对应位宽（2、4 或 8 字节）的原始位模式，偏移无需对齐，浮点操作完整保留 `-0.0` 与 NaN（含信号 NaN）载荷。
- `ByteBuffer.snapshot(b, i, m)` 成功时返回 `Option.Some`，其中是从 i 开始的 m 个字节构成的 `List[Byte]`。失败返回 `Option.None`。[快照](conformance/cases/dynamic/ok/byte-buffer-snapshot.sp)保留调用时的内容。可继续通过任一别名写入 b，也可以将旧快照写回 b，包括源区间和目标区间重叠的情况。

设缓冲区长度为 n，操作涉及 m 个字节。按数学整数检查[区间](conformance/cases/dynamic/ok/byte-buffer-bounds.sp)，须满足 `0 ≤ i ≤ n` 且 `0 ≤ m ≤ n - i`。空区间在末端也有效。写入成功返回 `true`，读取成功返回 `Option.Some`，区间外保持原样。区间无效或所需存储预留失败时写入返回 `false`、读取返回 `Option.None`，整个缓冲区保持调用前的内容。失败不撤销[实参求值](conformance/cases/dynamic/ok/byte-buffer-order.sp)已经产生的作用。

实现可以让非空快照与缓冲区共享存储，在下一次写入前分离。空写不需要分离，空快照不保留原字节存储。宿主因资源耗尽而终止的情形按 [S-safety](#s-safety) 处理，不构成一次返回。

### D-platform

创建程序实例时先绑定 [S-platform](#s-platform) 选定的私有操作，再以入口值调用一次纯连接函数。构造导出记录时不读取参数、不启动任务、不调用外部操作。运行时调用可以封在导出的闭包中，直到宿主调用对应入口才执行，见[延迟执行案例](conformance/cases/dynamic/ok/platform-connect.sp)。

平台控制本实例的启动、事件与退出。每次调用平台公开模块，含闭包、续接和恢复后的间接调用，都解析到该实例绑定的操作。多个实例可以共享已检查的代码。若写出服务各自保存独立的缓冲区，依次让 A 写入 `1`、B 写入 `2`、A 写入 `3`，两份结果应为 `13` 和 `2`。授权由本次操作对应的宿主核对。即使有写出权限，也仍可能遇到管道关闭等失败，由接口约定如何报告。

创建实例的运行环境决定授权。宿主必须在每次操作前核对该实例的实际请求，覆盖直接构造的请求、续接和重用的计划。拒绝时不得启动被拒的工作。[同一捕获计划交给两个实例](conformance/cases/dynamic/ok/process-instance-policy.sp)可得到不同结果。获准与启动成功、退出状态、数据是否完整是独立判断。

提供有界捕获时，`process.run(cmd)` 在本实例驱动 `process.capture(cmd)`。两者采用同一授权和收尾规则：

- 命令将程序路径与参数向量分离，不得自动拼接为 shell 文本；工作目录与环境按子进程设定，不得临时改写共享宿主状态。
- 宿主独立推进输入、标准输出和标准错误；授权拒绝、资源不足、启动失败与已启动进程的终止状态须分开报告。
- 每条输出流分别保留实际读到的前 N 个字节，当且仅当已读到更多字节时标为截断，并独立报告是否观察到 EOF；达到上限后仍须排出数据或按平台契约停止，进程退出不推出流已结束。
- 管理直接子进程的平台须等待并回收该子进程，但不自动承诺其派生后代已全部退出；若后代仍持有管道写端，平台可在约定时限后关闭读端并报告未见 EOF。需要进程组或作业对象回收时须由平台明示。

字节通道逐字节保持长度和顺序。`[0, 255, 65]` 经过实参、暂停、恢复和返回后仍为同一序列。不得按 NUL 截断、自动添加终止符或尝试文本解码。宿主绑定和恢复应答都要核对通道。实现可以复制或共享不可变缓冲区，必须保持普通列表的观察结果。

每次使用资源时，宿主在同一个同步步骤中核对实例、授权的资源表、槽位、代次与存活状态，并取得本次操作的使用权。未通过则返回 `StaleHandle`，不触碰资源。使用权覆盖暂停期间，直到操作完成或确认停止。关闭开始时先禁止新使用，已有使用权全归还后才能释放资源。再次分配前必须换代，代次耗尽时须停用该身份。关闭后的回调、其他实例交来的句柄和旧的关闭请求均不可操作复用后的资源。`Bracket` 负责安排释放，宿主负责上述检查，两项义务同时成立。

共用执行器负责 [D-task](#d-task) 的续接、启动顺序、胜负、取消和清理。平台负责实际 I/O、事件源、停止动作与唤醒。宿主调用可以立即返回，也可以交还控制权并在有应答时恢复。暂停保存当前调用、续接、活跃凭证、已暂存应答与全部清理义务。恢复只能消费对应调用的一份应答，不得重跑前缀、再次提交或跨实例唤醒。若应答在交还控制权前就绪，适配层须保留它或立即交付一次。

固定输入和同一串驱动应答时，阻塞等待和分步恢复具有相同的提交、取消、释放与结果顺序。实际应答到达顺序可因平台而异。取消请求发出后须等待宿主确认。完成关闭前须结束所承担的清理。宿主未作出约定应答时，不能把等待解释为成功或已取消。唤醒定位一次暂停的宿主调用，[凭证](#d-task)定位一次任务提交，资源句柄可跨多次操作使用，三者不能互相替代。

### D-task

并发工作由启动它的作用域负责。父作用域向外交付前，必须等所属工作完成或确认停止，并履行清理义务。此约束包括平台为提交启动的子进程和计算工作，具体管理范围由平台明示。请求取消、发出终止信号、复制凭证或丢弃返回值都不能解除责任。

延长工作寿命须显式交接。仅在更长寿的接收方确认接管该项工作及停止与清理义务后，原所有者才能退出，交接不能留下无人负责或双方各自释放的窗口。现有任务接口没有交接操作，不能从 `Race`、`All`、`Bracket` 或返回的闭包推导出后台执行权。平台自身的长期服务可由应用生命周期直接拥有。

纯任务构造与组合子（`Task.done`、`Task.request`、`Task.request_then`、`Task.bind`、`Task.map`、`Task.with_resource`、`Task.race`、`Task.all`、`Task.sequence`、`Cleanup.then`）均按普通纯函数求值，不触发任何宿主操作。见[纯组合子案例](conformance/cases/dynamic/ok/task-pure-combinators.sp)。

`task.run(driver, entry)` 在 `~>` 运行时边界驱动一棵良基 `Task` 树。共用执行器为每次普通提交、获取和清理签发全新的 `Ticket`。先登记原始请求和所属等待位置，再把凭证交给驱动。不同实例或不同运行之间的凭证不能互用。`Ticket.same` 比较提交身份，与请求内容、复制次数和当前存活状态无关。

驱动保存原票。`poll()` 可立即返回 `Pending`，`wait_any()` 可以暂停，但返回时必须是携带原票及依赖应答的 `Ready`。执行器按身份同时校验和取走一次完成权，清理期间暂存应答时也立即取走。取消须先取得同一份权利再调用 `cancel(ticket)`，等待 `Cancelled` 或 `AlreadyCompleted`。已暂存的应答直接消费，不能再次取消。失效、跨运行或重复的凭证，以及从 `wait_any` 返回的 `Pending`，均属驱动错误，不得拿它们恢复续接。见[两次提交相同请求](conformance/cases/dynamic/ok/task-fresh-ticket.sp)。

凭证只约束提交归属。将旧内容贴在合法新票上仍可能通过检查，实际应答内容须由驱动与宿主保证。

1. **`Done { value }`** 直接向当前外层作用域交付 `value`。
2. **`Suspend { request, next }`** 通过 `driver.submit(ticket)` 非阻塞提交请求。取得匹配凭证的应答后调用 `next(reply)` 继续推进。若外层取消该分支，调用 `driver.cancel(ticket)` 并按逆序展开已登记的清理栈。
3. **`Bracket { acquire, use, release, next }`** 为 `acquire` 签发凭证，通过 `driver.submit(ticket)` 原子提交获取请求。一旦宿主完成获取（包括 `driver.cancel(ticket)` 返回 `CancelOutcome.AlreadyCompleted { reply }` 的取消竞争窗口），执行器立即登记 `release(reply)`。若该分支已被取消，直接清理，跳过 `use` 和 `next`。否则运行 `use(reply)`。无论 `use` 正常结束还是被取消，`release(reply)` 都必须通过 `driver.submit_cleanup` 不可中断地完整执行（嵌套 `Bracket` 严格按后进先出逆序清理）。仅当 `use` 正常完成且 `release` 结束后，才调用 `next(inner)`。
4. **`Race { left, right, next }`** 先推进左侧到完成或等待。若左侧立即完成，右侧不提交。否则推进右侧。两路均有待决请求时可以并发等待。分支完成须包含它已进入的资源作用域的清理。首个完成的分支胜出，执行器停止败者，等取消确认和全部必要清理结束后才调用 `next(winner)`。例如 `race(done(1), request(2))` 无提交，交换两侧则先提交 2 再取消它。
5. **`All { items, next }`** 按输入顺序推进各子任务到完成或等待，先提交所有初始待决请求再接收应答。通过 `driver.poll`／`driver.wait_any` 推进至全部完成后，按原输入列表顺序收集结果传给 `next(results)`。外层取消时取消所有未完成子分支并等待全部清理完成。
6. **不可中断清理。** `Cleanup.Step` 必须经由 `driver.submit_cleanup(ticket)` 提交，平台宿主不得取消清理请求且必须给出应答。等待期间若收到同一任务树中其他分支的应答，先按活跃凭证与原请求校验并按到达顺序暂存。当前清理完成前不推进那些分支。若随后取消已有应答的分支，只消费其暂存结果，不重复请求取消。已完成获取的败者仍须释放。其他实例可以继续处理事件。

[竞争顺序案例](conformance/cases/dynamic/ok/task-race-order.sp)中，工具先取得资源并开始释放，计时器在释放期间到达，工具清理结束后先完成。若计时器在工具获取前先完成，则由计时器胜出，仍须等待获取的取消确认或已取得资源的释放。[形式化取消与清理模型](../proofs/Task/Cancellation.agda)覆盖这两条路径。

### D-machine

`task.Machine.step(machine, state, event)` 按普通纯函数调用 `machine.update(state, event)` 返回下一状态与命令列表。`task.Machine.simulate(machine, events)` 按输入列表从左到右在纯 `->` 世界里折叠状态转移并返回最终状态，不触发宿主操作。

`task.run_machine(driver, next_event, machine)` 在 `~>` 边界以 `machine.initial` 启动循环：每轮调用 `next_event()` 取得一个外部事件，以纯函数 `machine.update(state, event)` 计算 `(next_state, commands)`，调用 `task.run(driver, task.Task.all(commands))` 并发执行本轮命令并等待其清理与完成后，以 `next_state` 进入下一轮。

### D-app

lambda 捕获当前词法环境成为闭包。按 [S-container-scope](#s-container-scope) 展开后，块体在调用时执行。直接绑定的函数值按 `static` 的初始化或 `property` 的选择规则求得，调用已取得的函数不重复求其初值。对普通应用先求值被调用者，按源码顺序从左到右各求值一次到达的实参，再代入并求值函数体。[重载调用](#s-overload)和[运算符展开](#s-operator)遵守相同顺序。声明和筛选均不求值。每次执行展开后的调用都求值一次选定的目标表达式，未选目标不求值。[带运行时副作用的目标](conformance/cases/dynamic/ok/operator-evaluation.sp)中，`apply` 与 `++` 都依次记录 `pick`（1）、`left`（2）、`right`（3），再计算 `Int.subtract(8, 3)` 得到 5，最终组合结果为 1235。短路条件仍使用 [D-if](#d-if)。具名函数绑定的环境包含自身，以允许结构递归或 `~>` 下的常规递归。

### D-erasure

以完整程序的严格求值为准。[显式承诺](#s-erased-parameter)和[自动擦除](#s-erasure)都只允许省去数量为 0 的值传递、存储和捕获。即使回调的形参或记录的字段标记为 `erased`，实参和字段初值中的[运行时副作用](conformance/cases/dynamic/ok/erased-callback-request.sp)仍须按原顺序保留。完整项先通过 [S-safety](#s-safety)，之后只有结果无需求且已确认纯、终止的计算才可随之省略。缺少任一保证时，仍须在原控制流内按原顺序执行，丢弃不需要的结果。

1. 先求被调用者，再从左到右求到达的实参，最后调用。保留求值次数和共享关系。不得把运行时调用复制到依赖它的索引、证据或多次投影处。字段初值、默认值和闭包捕获来源同样适用。
2. 保留分支选择、短路与运行时副作用次序，未进入的路径不执行。擦除不能把调用提前到[闭包的构造](conformance/cases/dynamic/ok/erasure-closure.sp)，也不能使发散变成成功返回。
3. 运行时保留所有需要的值，包括通过[实参类型推断的动态索引](conformance/cases/dynamic/ok/erasure-inferred-index.sp)。调用点可以传入已经求得的局部值，无须重新计算索引或从记录布局反射类型。

在[两个运行时实参](conformance/cases/dynamic/ok/erasure-effect-order.sp)中，`ignore` 的两个形参都可擦除，但两个实参分别向 `Ref` 依次追加 1 和 2；完整执行后返回 12。

### D-interpretation

每处隐式解释执行 [S-interpretation](#s-interpretation) 已选定的函数应用。运行时先按原顺序对接收者求值一次，将结果绑定给内部接收者 后求定义体，即使定义体多次引用或完全不引用实例成员。取得函数值与随后调用该函数遵守 [D-app](#d-app)。类型中的解释沿用纯项的归约规则。运行时不重新选择解释。

### D-record

记录构造只对独立 field 的实参或选定的默认值求值，不预先执行派生定义。普通类型得到带类型名的记录值；cases 内普通分支类型的构造保留其已核验的分支归属，归纳类型本体不可直接构造。字段选择读取已求值字段。

`as super` 和 `refines` 的投影都只取已保存的基础字段。精化引入对已到达的源表达式只求值一次，不执行字段默认值。依赖索引和合成的证据只引用稳定结果，不得重跑带运行时调用的表达式、提前执行短路跳过的计算或插入运行时断言。擦除载荷不丢弃已到达的运行时副作用，见 [D-erasure](#d-erasure)。

选择派生成员时，先将接收者表达式求值一次。按 [S-member-lookup](#s-member-lookup) 绑定该值，在定义处的词法环境中求 property 的定义体。选择 method 按其 property 展开取得函数值，调用才按 D-app 执行。向上转换也只求源表达式一次，按 [S-relation-completeness](#s-relation-completeness) 取得各目标字段。允许共享纯计算，不承诺缓存、对象身份或额外的物理槽位。

### D-nat-match

本规则覆盖一般记录、归纳分支与字面量的 `match` 动态求值（保留既有规则 ID）。`match` 先求值主语一次，按源码顺序检查模式，选择第一条成功臂；模式失配就跳过该臂的守卫。模式成功后按 [D-if](#d-if) 求值守卫的完整主语；失败则丢弃本臂的局部绑定，保留已发生的操作及完整的匹配主语，继续尝试下一臂。只有模式和可选守卫都成功，才求值该臂结果，后续臂不执行。Nat 加法一类程序靠对 `previous` 的结构递归减小。

### D-if

元组作为匹配主语时，先从左到右各求值一次全部分量，包括嵌套元组和 `_` 对应的位置，再匹配保存的值。模式失配可以停止检查剩余投影，但不跳过构造，也不在下一臂重跑构造表达式。即使只有兜底臂，也须按 [D-erasure](#d-erasure) 保留副作用。因此 `if (false, tick())` 和 `let p = (false, tick()); if p` 都执行一次 `tick()`。见[运行次序](conformance/cases/dynamic/ok/tuple-order.sp)。若可能失配的前项之后还有副作用，工具可发出提示；需要跳过后项时使用嵌套 `if` 或守卫。

只执行 [S-if](#s-if) 展开得到的普通绑定和匹配。每个到达的匹配主语只求值一次，即使该分支的默认模式已静态确定成败。整体匹配失败时转入原环境的失败分支，跳过成功正文。具名条件在选中分支绑定其证据。额外的证明计算按 [S-condition-evidence](#s-condition-evidence) 使用纯全条件或稳定结果。只执行选中分支。归约中主语尚不足以决定所需模式时保留中性匹配，不能据此跳到兜底臂。`if` 不增加内核计算规则或运行时类型分派。

## 跨层性质

基础子集中，静态接受的闭项必须求值得到具有该类型的值。对一般程序，在满足 [S-safety](#s-safety) 的环境中，每一步保持类型。纯全计算必然返回值，运行时计算（`~>`）可以返回值、执行宿主操作或修改可变状态或发散。运行时失败在任何纯度下都不合法。

静态判断与动态结果必须分开记录。不能把二者合成一个 `success`。跨层性质是规范自身的要求，不是符合性案例层。
