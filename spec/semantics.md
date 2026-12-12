# 语义

文档规定语义。具体语法识别以 [Ohm 文法](grammar/spore.ohm)为准，结构解释见[语法正文](syntax.md)。规则 ID 与状态登记在 [rules.toml](rules.toml)。实现给出观察，套件对照案例预期判定；冲突须按[分诊流程](conformance/README.md#证据与分诊)处理。某条规则只有在单独形式化后，才会明确把权威移交给对应形式源。

静态合法性与动态行为是不同判断。类型判断成功不表示求值得到某个结果。

## 覆盖范围

当前基础子集覆盖整数、布尔和字符串类型、绑定、函数与应用、记录、归纳分支、成员字段选择、模式匹配，以及基于 Nat 的结构递归。这里给出了这些构造的静态规则、动态规则和跨层要求。

基础子集的文件级具名值使用 `static` 绑定，函数体和表达式块中的局部值使用 `let`。该子集不含宇宙多态、`Self` / `property` / `method`、类型侧结构补全、证明成员 / `axiom`、`~=` / `~~`、精化、泛型索引或嵌套模块系统。与其中部分构造相关的静态规则已作为 `documented` 登记，并在下文按概念归类；实现可以报告 `unknown`，不能将其判为符合或拒绝。

基础子集与已登记规则之外的构造，Ohm 只判定语法，语义覆盖由实现观察；[规则状态](README.md#规则状态与验证边界)不等于形式化程度，不划分新的语言 profile。

## 公共语义对象

- **项**：字面量、名字、lambda、应用、记录构造、成员选择、`match`、块。
- **类型**包含预设的 `Int`、`Str`，函数类型 `A -> B`，以及普通记录类型和归纳分支类型。标准环境的 `Bool` 是 [builtin](stdlib/builtin.sp) 定义的归纳类型。
- **值**：整数、布尔、字符串、闭包、记录，以及分支构造项。
- **上下文**：名字到类型（静态）或名字到值（动态）的有限环境。
- **Nat**：用户给出的 `type Nat { cases { ... } }`，在 `cases` 中声明 `case Zero;` 与 `case Succ { field previous: Nat; }`。无后缀的十进制整数字面量属于 `Int`，不自动变成 `Nat` 构造项。扩展数字写法的识别不决定其类型或后缀含义。

## 静态语义

### 表达式上下文与元组约定

类型注解与类型值使用普通表达式语法；注解是否得到合法类型仍须静态检查。类型别名在结果块中使用 `let T = expression;`，在容器侧使用 `static T = expression;`，不产生新名义类型。`static X = n + 1;` 可以只是普通值绑定；名字大写不改变其类型。

元组的表面结构、参数列表和元数由 [G-tuples](syntax.md#g-tuples) 规定。`()`、`(a,)`、`(a, b)` 构造对应元数的元组表达式，不能仅凭注解上下文或额外分组就将它们视为元组类型。零元组类型写作 `(:)`，单元素类型写作 `(: A,)`，多元素类型写作 `(: A, : B)`，依赖字段可以命名。`(:): Type@<0>`、`(): (:)`，零元组记号固定指向标准库声明。`(:)` 展开为普通空记录类型 `builtin.Unit`，`()` 展开为 `builtin.Unit {}`。空记录 η 给出任意 `x: (:)` 与 `()` 的定义相等，局部同名类型仍有自己的声明身份。分组 `(a)` 不创建元组。元组类型和值的检查与求值尚不属于已覆盖的基础子集，不能由 Ohm 接受推定成立。

内置 `Unit` 与用户另外声明的同名 nominal 记录是独立结构；无隐式转换。函数实参数量与元组元数分开：零参调用 `f()` 不等于 `f(())`，一个元组实参不会自动拆成多个实参。模式中的 `_` 不引入绑定；新名字模式必须写 `let name`；命名的零字段构造器必须用花括号。

### S-holes

表达式 `_` 请求推断器根据上下文求解；`@{}` 则明确保留待完成义务。显式 hole 可以记录当前位置的上下文与预期类型，但不能仅因类型可推断就自动填为一个实现。每次出现独立，不参与名字解析，也不跨位置统一。当前没有命名 Hole 或内部载荷语法；工具可按源码位置标识目标，但不得据此共享解。

在普通统一确定期望类型后，若表达式 `_` 的目标是条件证据、其反证或 `builtin.Empty`，按 [S-condition-evidence](#s-condition-evidence) 合成。例如 `use_nonzero(x, _)` 的第二个实参可以取自当前匹配臂。未解或歧义的请求使完整程序被拒绝。`@{}` 始终保留义务。

含显式 hole 的稿件可以通过语法识别并作为未完成文档保存；它不能作为完成的定义、可运行产物或已检查证明被接受。实现尚不支持这些义务时可以报告 `unknown`，但不能用 hole 构造任意类型的已验证项。该规则为 `documented`；当前语法检查器不实现求解、完整性检查或证明验收。

### S-list-literals

列表字面量构造标准库的有限、有序归纳族 `List[A]`。其参数 `A` 是元素类型；`Empty` 是无字段分支，`Item` 有 `value: A` 与 `rest: List[A]` 两个公开字段。这个严格正归纳定义使用普通 MLTT 类型形成、构造与消去规则，不增加内核原语。字面量的类型总是 `List[A]`，包括空列表和单元素列表，不暴露某个分支类型作为推断结果。

预加载的 `List` 与显式导入后的 `builtin.List` 指向 [builtin.sp](stdlib/builtin.sp) 中的同一声明。列表字面量的展开固定引用该声明的两个构造器。透明别名保留其名义身份；局部定义的同名类型即使具有相同的分支与字段，也不能截获字面量。

类型检查先为整段列表建立一个共同的元素类型约束：

1. 有期望类型时，若它经通常的透明展开得到标准 `List[A]`，就以 A 检查每个元素。绑定注解、字段类型、函数参数和返回注解均可提供这种期望；元素的已核验分支注入等普通类型检查规则保持适用。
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

### 绑定与应用

#### S-bind

局部词法绑定 `let name: T = e` 只允许在函数体和表达式块中，要求 `e` 具有类型 `T`，并把 `name` 加入当前词法上下文。缺少注解时使用 `e` 的推断类型。该名字只在这个块及其嵌套词法作用域内可用，不能标注外部可见性，也不成为容器的可选择成员；返回其值或由闭包捕获不等于导出这个名字。

容器侧的 `static name: T = e` 使用相同的初值类型检查规则，但名字属于容器成员域。lambda 若有函数类型注解，参数按该注解检查函数体。块内的 `e;` 按顺序执行并丢弃结果。末尾表达式决定整个块的类型，只有声明或语句的非空块具有 `Unit` 类型。

#### S-app

普通数学函数 `A -> B` 保证对每个合法输入都纯且终止。具名函数、lambda、函数 field 和绑定接收者的方法都遵守同一约定，包括它们调用的回调。递归须有良基依据。无法保证终止的调用必须在函数契约中标注 `Diverge`，不能隐式当作普通箭头使用，也不能进入类型、证明或定义归约。宿主作用与运行时失败各有独立的约束，`Diverge` 只表示可能发散。

应用 `f(a1, ..., an)` 先取得 f 的函数类型，再检查参数组、实参个数和依赖类型。若 f 本身不可调用，按 [S-interpretation](#s-interpretation) 检查被调用位置。将 `Int`、`Bool` 或 `Str` 当作函数调用属于类型错误。

#### S-interpretation

在类型或分支 S 的直接正文中，[`as T = e;`](syntax.md#g-interpretation) 定义一个普通依赖函数 `(self: S) -> T(self)`，其函数体为 e。字段与分支收集完毕后，在声明处的词法作用域、层级、参数和索引下检查规则。T 和 e 都可以引用当前实例 `self`。

在声明处检查 T 是良构类型，按定义归约后的外层构造分类。当前只允许下面两类解释，每个类型或分支在自己的正文中每类至多声明一条。同类声明即使宇宙层级、参数组或签名不同，也在重复声明处报歧义，无须等到使用时。

| 类别 | 声明目标 | 启用位置 | 例子 |
| --- | --- | --- | --- |
| 类型解释 | 宇宙 `Type@<u>` | 要求一个类型的位置，包括注解和已知要求宇宙的实参 | `as Type@<0> = self.Obj;` 使 `x: c`、`List[c]` 分别按 `x: c.Obj`、`List[c.Obj]` 检查 |
| 函数解释 | 函数类型，含依赖函数和显式或隐式参数组 | 应用中直接被调用的项 | `as (self.Domain -> self.Codomain) = self.apply;` 使 `f(x)` 按 `f.apply(x)` 检查 |

省略的宇宙层级按 [S-universe](#s-universe) 推断。透明别名可以展开为上述目标。`as Int = 42;` 的目标是普通数据类型，须拒绝。对于任意 `A: Type`，`as A = self.value;` 也须拒绝，不能等实例化后才确定类别。每条规则都须独立核验类型、纯性和全定义性，含传递调用。即使从未使用，也拒绝循环论证、未解目标和可能失败的计算。例如 `type Loop { as (Int -> Int) = x => self(x); }` 循环使用正在检查的规则。

规则随 S 可见，不引入名字、构造参数、独立的相等分量或 `<:` 关系。公开解释须保持[当前视图的相等](#s-equality)，依赖目标在第一阶段沿同一性证据运输，第二阶段也可沿相应的路径运输后比较。类型中的计算仍须满足纯性和终止要求。

1. 先检查原项 s，展开其静态类型 S 的透明别名。原项已经是类型或函数时，在对应位置直接使用。层级或调用参数不合要求时按普通规则报错，不重试解释。
2. 只取 S 直接声明的对应类别，不沿父类型、成员或精化投影寻找解释。代入层级、实参和接收者后检查结果。函数位置先确定签名，再检查调用实参。不得试调用、比较结果类型或根据声明顺序选择规则。
3. 解释与同一源、同一目标的已核验[子类型转换](#s-relation-completeness)冲突时，在使用处报错。没有对应解释时沿用普通检查规则。选定的解释只展开为该依赖函数的一次应用，禁止串联解释或借助子类型转换及精化引入凑出目标。

当上下文已确定需要一个类型时，可以展开类型解释。例如在 `Refined[Schema, s => s]` 中，族的结果位置要求一个类型，可以使用 `Schema` 为 s 声明的类型解释。仅有待解的 `?A` 时保留原项，不枚举解释推断泛型实参或公共类型。`let t = s;` 和 `id(s)` 都保留原结构。

仅知道期望类型是函数类型，不会触发函数解释。给定上表的 f，传递函数值要写 `map(f.apply, xs)`，不能靠 `map(f, xs)` 自动取出操作。成员查找、构造器、模式、默认匹配、相等载体和普通值转换均不搜索解释。

### 数据构造与模式匹配

#### S-field-unique

同一类型的 `field`、`property` 和 `method` 共用实例名字域。同一正文不能用多个声明定义同一实例名字，即使一个是 field、另一个恰好能实现它。只有继承来的独立 field 可以按 [S-member-specialization](#s-member-specialization) 特化。

容器侧绑定与实例 field 分别查找。派生成员展开为带接收者的关联函数，在定义它的类型上保留该关联名字，不能再声明同名 `static` 或 `fn`。这个展开不自动提供可从源码选择的 `T.member`。`type`、`module`、`static` 和 `fn` 都不计作实例 field。

#### S-case-ctor

直接正文没有 `cases` 的普通 `type` 或 `case` 提供记录构造形式 `T { fields }`。原语类型使用登记的引入规则，见 [S-primitive](#s-primitive)。构造实参只对应当前视图仍独立的 field。必填项须齐全，不能重复，不能额外给出 property 或 method，即使给出的值与定义相同。按依赖顺序检查各项的类型，已特化的成员使用其定义。基础子集尚不含默认值；扩展中的默认值按 S-member-defaults 检查。空记录写 `T {}`；`T` 单独出现是类型项，不是 T 的数据实例。

正文显式列出 `cases` 时没有额外的本体构造器，实例必须来自已声明分支。即使只有一个分支，也不自动选择它。`type Never { cases {} }` 没有值；`type EmptyRecord;` 与 `type EmptyRecord {}` 是可构造的空记录。带公共字段的空 `cases` 也不会退化成记录。

#### S-inductive

`cases { ... }` 只能直接属于类型正文，内部用 `case` 声明分支。分支自己的正文也可包含一个 `cases` 块。每个直接分支 `T.C` 都获得到 T 的分支注入并继承公共实例要求。普通嵌套 type 位于 cases 外时只组织名字，不自动建立这种关系，也不计入分支集合。

cases 是透明分组，不引入绑定、可见性或新的词法作用域；其中的类型直接进入所属类型的容器侧名字域。每个类型的直接正文至多有一个 cases 块，重复块即使为空也拒绝；分支名字不能重复，也不能与 cases 外的辅助类型或其他容器侧绑定重名。`case` 不接受 `pub` 修饰符，直接继承所属类型的可见性。文法共享声明入口；cases 的所属是静态义务。

在每个固定的参数／索引实例下，归纳类型由所有可适用分支覆盖且分支互斥。分支没有 cases 时是普通记录分支，有 cases 时是嵌套归纳分支；只有前者具有直接记录构造形式。每个值在同一归纳根下有唯一的分支归属，不能通过新增外部关系让它同时落入两个兄弟分支。

归纳子根的全部分支须被父根覆盖；归纳父根须覆盖既有子根的全部分支。覆盖检查依据已建立的关系与索引，不按分支名称或数量判断，也不自动复制分支命名空间。`case C;` 引入新分支，不是 Existing 的别名。分支与其他类型的关系写在该 `case` 或类型的定义头上，如 `case C <: Existing;`、`case C :> Existing;` 或 `type Child <: Parent`；定义完成之后不能再补关系。新增父抽象的正文约束必须由既有能力或合法默认值满足。

分支子类型可以增加字段和要求；父分支匹配接纳其子类型，向上使用不修改源值。匹配只提供当前分支视图的成员，不恢复隐藏的具体子类型。相等和重建采用[同一组分支与独立字段](#s-equality)。公共字段经多条路径到达同一要求时只保留一份一致解释，不生成重复成员。分支可被多个归纳根通过已核验关系接纳，但同一根内不得重叠；不能以先匹配哪个分支解决冲突。

这里规定 Spore 的分支覆盖与构造模型，不据此引入未经定义的通用归纳原理、严格正性算法或构造器重建等式。现有 Nat 结构递归基础子集保持不变。

#### S-match

`match e { T.C { ... } => e_c, ... }` 从 e 的静态类型确定合法模式，并要求穷尽。对带 cases 的类型 T，依据该视图公开的完整分支集合检查，包括索引排除的不可能情况及公开的嵌套分支。普通记录可解构自身视图中的独立 field。可显式匹配 `e.p` 的结果，但记录模式不能把 property 或 method 当作构造字段。仅有 `S <: T` 不能把 S 当作 T 的可测试分支，即使有兜底也拒绝。模式只能点名当前视图中在此处可见的字段。各臂按同一结果族 `R` 检查，主语为 s 时整个匹配的类型为 `R(s)`。仅当结果族为常量时，各臂直接按同一固定类型检查。

按源码顺序选择第一条成功的匹配臂。模式可以重叠，重叠臂的结果不要求相等；兄弟分支的类型互斥与匹配臂的重叠是不同判断。兜底只覆盖剩余输入，不扩大合法模式范围。完全不可达臂的诊断政策及带 guard 的覆盖规则仍见待定设计，不能把任意条件视作覆盖所有输入。

模式中的新绑定逐处写 `let name`，如 `T.C { value: let x }`、`(let left, let right)`。绑定只在成功分支可见。构造头引用已有类型，`_` 不绑定。对 MLTT 归纳类型，若整个匹配在动机 `C(s)` 下检查，构造子分支按该分支的值 `c` 检查为 `C(c)`，字段可依赖前面的字段。空分支集合容许空匹配消去到期望类型。[MLTT 基础](#s-builtin-mltt)

对原语整数字面量匹配，若整个匹配在动机 `C(s)` 下检查，字面量分支 `k` 按 `C(k)` 检查。残余 `_` 分支由内核原语字面量消去保证主语不等于已列字面量，对每个已列的 k，证据类型 `when (k = s)` 在该分支归约为 `builtin.Empty`。

在检查每个子模式时使用该位置的期望类型。遇到 `builtin.Refined` 时先按 [S-refinement-pattern](#s-refinement-pattern) 展开，再做通常的模式合法性和覆盖检查。在第 i 臂可使用当前模式成功的证据和每条先前模式失败的反证。它们来自实际选择该臂的有序匹配，见 [S-condition-evidence](#s-condition-evidence)。

#### S-default-match

每个 `type` 或 `case` 的直接正文至多声明一条默认匹配规则。它随所属类型可见，不引入成员名字，不接受单独的可见性标记、外部登记或局部覆盖。收集完字段和分支后，在声明处的词法作用域、参数与索引下检查规则。此处 `self` 绑定该类型当前实例。实例化规则时保持名字的声明身份，遵守 [S-view-elimination](#s-view-elimination) 与 [S-match](#s-match)，不能借公开规则观察静态视图隐藏的字段或分支。

| 类型正文 | 对当前实例的操作 |
| --- | --- |
| `match P;` | 等价于 `match P = self;`，直接匹配实例 |
| `match P = e;` | 按 e 的静态类型检查 P，显式匹配 e，到此停止 |
| `match = e;` | 继续使用 e 的静态类型的默认匹配规则 |

规则中的 P 可以嵌套，但任何深度都不得以 `let` 引入绑定。需要取出数据或证据时在使用处显式写模式。e 可以是字段投影、运算、方法调用或其他表达式。对所有合法实例，必须静态确认规则引入的所有计算纯且能终止并产生值，包括 e、P 的构造头中的计算及其传递调用。不得以宿主 I/O、可能失败的运算、未完成目标或未经核验的终止假设满足此义务。条件原主语仍按所在上下文检查。

省略模式时，先确定主语的静态类型，按定义相等展开透明别名，取得该类型自身的规则并代入参数。不得搜索父类型、隐藏子类型、同名构造器或转换函数。类型无法确定、缺少规则或规则不合法时拒绝。委托展开也必须可证有限，直接或间接回到同一未减小目标、无限增长的类型实例链以及通过条件或函数间接形成的未证终止递归均拒绝。检查覆盖声明本身，不能等到执行某条分支时才发现循环。

标准库在 `Bool` 内声明 `match Bool.True {};`。预加载的布尔字面量是可遮蔽的透明定义，在 `Bool` 下有 `true ≡ Bool.True {}` 和 `false ≡ Bool.False {}`。静态类型已经是 `Bool.True` 或 `Bool.False` 时，分支自身的规则分别委托给标准库的 `true` 或 `false`，与先转为 `Bool` 再测试的结果一致。此约定不改变其他类型的默认匹配查找。裸条件不会自动调用判定器，`x ~= y` 与 `x ~~ y` 分别形成 Id 与 Path 类型，两者都不提供布尔判定。`==` 和其他普通中缀表达式按结果类型取得规则。

#### S-if

`if C { a } else { b }` 展开为普通匹配。显式条件 `P = e` 直接产生 `match e { P => a, _ => b }`，不查询 e 的默认规则。带臂的完整 `match` 也始终观察原主语。仅当条件省略模式时使用 [S-default-match](#s-default-match)。

展开裸条件 `s` 时，用新鲜局部变量保存 s 的值，作为规则的 `self`。若规则有显式模式，按上式匹配；若规则委托给 e，则将 e 作为下一个裸条件。所有代入均避免捕获。例如 `UserType` 声明 `match = self.enabled;` 且 `enabled: Bool` 时，`if get_user() { a } else { b }` 展开为以下形式。

```text
{
    let u = get_user();
    let flag = u.enabled;
    match flag { Bool.True {} => a, _ => b }
}
```

条件列表从左到右展开。首项成功臂继续展开余项，全部成功才进入 a。每项主语在该项新绑定建立前检查，成功绑定和索引精化供后续条件及 a 使用。各条失败路径在进入列表前的词法环境中检查同一个 b，并按 [S-condition-evidence](#s-condition-evidence) 提供可形成类型的整组反证。模式绑定只位于成功路径。`else if` 在该失败环境中开始新的条件列表。最终 `else` 必需，结果类型、覆盖及依赖消去均服从展开后的普通匹配规则。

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
| `property x: T = b;` | 将完整接收者绑定到 self 后求 b | 否 |
| `method f(x: A) -> B = b;` | 绑定接收者，得到函数 `(x: A) => b` | 否 |

`property` 和 `method` 统称派生成员。`method f(x: A) -> B = b;` 在实例侧展开为 `property f: (x: A) -> B = (x: A) => b;`。若方法体为结果块，整个块作为 lambda 的主体。展开保留层级、参数分组、依赖结果、可见性与递归绑定。`method f() -> B = b;` 给出 `() -> B`，不能代替要求 B 的 field。`e.f` 取得绑定函数，`e.f()` 才执行零参方法体。

方法名后的隐式参数组在展开时绑定于函数类型和对应的 lambda。例如以下两种声明各自给出同一个绑定函数。

```text
method map[B](f: A -> B) -> Option[B] = Option.monad.map(f)(self);
property map: [B] -> (A -> B) -> Option[B] = [B] => f => Option.monad.map(f)(self);
```

两种声明都允许取出 `sample.map`、用 `sample.map(f)` 推断 B 或用 `sample.map[Int](f)` 补传 B。检查 property 的定义体时，期望的隐式函数类型允许省略外层 `[B] =>`。[隐式参数与推断](#s-generic-inference)

派生成员可直接声明，也可特化继承的 field。两者都在定义处固定。定义在 T 上的派生成员展开为带隐式接收者的关联函数，签名不含 `Self` 时接收者类型是 T，继承使用时先取得 T 视图。签名使用 `Self` 时，按 [S-open-self](#s-open-self) 以 `[Self <: T](self: Self, ...)` 检查。继承保留原声明身份与词法绑定，不在子类型中重新解析定义体。

向上使用只提供目标契约的成员。父类型自己定义的派生成员使用父定义。若父类型声明的是 field，读取的是转换时提供给该 field 的值，见 [S-relation-completeness](#s-relation-completeness)。父视图不能再找回子类型的其他成员。

例如 `c: Counter` 时，`c.value`、`c.next()` 使用实例成员，`Counter.step` 使用 Counter 类型项自己的成员；不能把 `c.step` 改查为 `Counter.step`。两个成员域可以有同名成员，但不互相回退。

类型项本身也是项。若 `Nat: Monoid[Nat]` 已成立，则 `Nat.op` 以及 `m: Monoid[Nat]` 时的 `m.op` 都访问当前结构项自己的 op 字段；这不让 `n: Nat` 获得 `n.op`。成员是否可用取决于接收者的契约，不取决于变量名大小写。

#### S-associated-function

关联函数由所属类型或分支在自己的正文中以 `fn f` 声明。其身份由包、模块、容器路径和 f 确定，调用写作 `T.f(args)`。普通类型和原语类型共用这条规则。模块与类型先收集同一作用域的声明头，再核验签名和定义体，因此签名可引用后写的同级类型，函数可按终止规则递归。

族级函数自行绑定所用层级和参数，可在整个族上选取。例如 `List.inductor[A](C, empty, item, xs)` 的 A 是归纳器的隐式参数。成员的签名或实现若依赖外层类型实参（含经其他成员产生的依赖），选取它时须确定这些实参，如 `Box[Int].make`。容器侧函数只在原声明的作用域中完成定义。语法拒绝后写的 `fn T.f` 声明头和带正文的归属判断。导入、再导出与透明别名按原声明路径选取既有成员。

#### S-static-unique

容器侧的 `type`、`module`、`static` 和 `fn` 共享名字域，禁止同域的重复定义；待补声明与其唯一兼容定义是同一个绑定。它们与 `S-field-unique` 的实例域分别查找。

#### S-static-no-inheritance

`Child <: Parent` 及其反向写法 `Parent :> Child` 只建立实例侧的可替代关系，不把 Parent 的容器侧成员加入 Child。`static` 数据、函数值与 `fn` 统一不继承；公设、嵌套类型和模块也不沿子类型关系复制名字。cases 建立的分支注入遵守同一边界，公共实例要求仍按 S-inductive 继承。

即使 Parent 的成员是 `pub`，缺失的 `Child.member` 也不能回退到 `Parent.member`；Child 的正文同样不能沿父类型关系补找未绑定的裸名字。普通词法作用域查找仍按定义位置进行，不沿子类型关系扩展或重新绑定。

复用必须明确来源：直接调用 `Parent.f(child)`，或在 Child 内声明 `static f = Parent.f;`、带签名的绑定或转发 fn。新绑定仍须满足自己的注解和证明义务；复用 `Parent -> Parent` 函数不自动得到 `Child -> Child`，也不改变原函数体中的名字绑定。

实例 field 和证明 field 的继承不受这条规则取消。property 和 method 只继承实例选择，不复制成子类型的容器侧 fn。派生定义中写 `Parent.step` 时始终访问 Parent 的成员；即使 Child 声明同名 static，也不重新解释成 `Child.step`。

例如已核验 `Nat <: Int` 且 Int 自己声明 neg 时，`Int.neg(n)` 可以按原签名接收自然数，结果仍由原签名决定；未自行声明 neg 的 Nat 不允许 `Nat.neg(n)`。不因为成员恰好是函数就提供另一套继承规则。

#### S-open-self

派生成员隐式绑定的 `Self` 是当前完整接收者类型，只提供类型身份，不提供本体构造器或容器侧成员。可以把它用于注解、类型实参和返回类型，并返回已有的 `self`；不能写 `Self { ... }`、`Self(...)`、`Self.step` 或 `Self.make(...)`。这不是“字段补齐即可构造”的限制：即使类型没有数据字段，也不能通过隐式 Self 构造。分组、局部别名或传递 Self 不增加这些能力。

需要构造或访问静态成员时，使用明确的类型项，如 `Counter { value: 1 }`、`Counter.make(1)`、`Counter.step`；构造结果具有该具体类型，不自动缩小为 Self。Self 已是完整接收者类型，不能再次写 `Self[B]`。继承来的派生成员仍在定义它的类型上展开。以父类型注解的接收者选择它，不恢复原始子类型。签名中的 `Self` 是有上界的接收者参数，返回已有的 self 时保留调用处的具体类型，但不能覆盖派生定义。

普通 `fn`／`static` 不引入隐式接收者或随子类型重新绑定的 `Self`。要保留实参的具体子类型，可显式写 `fn keep[T <: Counter](value: T) -> T { value }`。`Self` 的拼写仍是普通名字；显式同名参数按普通参数检查，外围隐式 Self 的引用仍保留上述能力限制，不能因改名或捕获而得到构造器或静态成员。

#### S-static-capture

类型（包括分支类型）中的 `static` 与 `fn` 不绑定某个实例，不能捕获该实例的数据；读取实例数据须显式传入接收者。这不禁止结果块里的函数按词法作用域引用外层已经绑定的 `self`；`fn` 与同位置的 `static` 函数值使用相同的捕获规则。

#### S-type-item-membership

`type Z: T` 声明类型项 Z 具有类型 T，不推出 Z 的数据实例属于 T，也不推出 `Z <: T`。`:` 始终表示归属；是否需要以及如何补全结构，取决于目标类型和声明提供的定义。

简写 `type A: B` 与 `type A where A: B` 对 A 产生相同的归属义务。`type A: Type@<1> where A: B, A: C` 同时检查 A 的宇宙层级与两份结构契约。各项归属先分别核验，再对同一目标检查[路径相干性](#s-path-coherence)。同名成员共享唯一兼容定义，见 [S-membership-completion](#s-membership-completion)。显式宇宙归属约束类型形成时推断的层级，见 [S-universe](#s-universe)。

以具体结构 C 为目标时，Z 自己提供的容器侧 static 成员作为 C 的独立 field 所需的命名实参；fn 先展开为 static 函数。只收集所需成员，额外 static 不传入构造器；普通实例成员（包括证明成员）不能替代类型侧参数。C 的派生成员不要求同名实参。缺失字段可使用 C 的合法实例默认值，其余字段、实现与性质证据必须补齐并核验；不能沿 Z 的实例父类型查找 static 填补缺项。显式复用产生的自身绑定可以参与检查。构造 C 的结构不替换新类型 Z 的名义身份、实例定义或其他容器侧成员。

`Child <: Parent` 与 `Parent: C` 不推出 `Child: C`。相反，若 `Parent: C` 且 `C <: D`，同一个类型项 Parent 可以按 D 使用；后者保持同一个接收者，不是把 Parent 的结构复制给 Child。

参数化声明中的归属约束应用后的类型项。`type Z[A: Type]: C` 与 `type Z[A] where A: Type, Z[A]: C` 都要求每个合法 A 对应的 Z[A] 属于 C。C 可以依赖 A，规则不因目标名为 Monad 或 Functor 而改变。要给整个族提供跨参数的结构，可在 Z 的正文中定义一个具名结构值，如 `static monad: Monad = ...;`，使用处选取 `Z.monad`。

本规范中的抽象／具体描述直接本体构造能力：归纳根及归纳分支没有本体构造器，普通记录类型有构造形式，但仍可能需要字段或证据。这个分类不等于有值／无值，也不将宇宙误当成归纳类型。结构契约 C 的层级不决定 T 的层级。类型族参数在名字后的 [] 中声明，不能用 `type Fin: Nat -> Type` 给一个未声明参数的类型补出泛型应用能力。

抽象类型可以作为归属目标。完整定义仍须提供合法结构值或已核验的归属依据，使每个实际值具有明确分支；分支可以对使用者隐藏，不能不存在。只有公共 static 字段而没有分支依据时，归属义务尚未完成，完整程序须拒绝；不能因只有一个候选、成员形状相似或声明顺序而自动选择分支。本轮不新增给类型项提供任意结构表达式的初始化入口，也不把 `type Z: Abstract { ... }` 一律作为非法句法。

不同分支类型项可以分别属于另一分类的不同分支，再统一作为其抽象父类型的项使用：

```spore
type Kind { cases { case Left; case Right; } }
type Item {
    cases {
        case A: Kind.Left;
        case B: Kind.Right;
    }
}
static a: Kind = Item.A;
static b: Kind = Item.B;
static value: Item = Item.A {};
```

这里 `Item.A <: Item` 与 `Item.A: Kind.Left` 作用于不同层面；不推出 `Item: Kind`、`Item <: Kind` 或 `Item.A {}: Kind`。两分支也可属于不同目标家族，只有已核验的共同归属才能让它们被同一抽象类型接收。左侧自身的 cases 列表不自动为左侧类型项提供右侧的分支身份。

#### S-applied-family

Functor 是参数化的类型族，Functor[types, types] 是其应用得到的函子结构类型；Applicative、Selective、Monad 通过子类型关系逐步增加要求。types 是范畴结构项，其 Obj 字段为 Type，不与宇宙 Type 本身混同。

Option 的 Monad 结构描述整个一元类型族及其跨元素类型操作。Option[Int] 是应用得到的数据类型，不因 Option 的 Monad 结构而自动成为 Monad 的项，数据值也不是这份结构。`type Option[A: Type]: Monad` 只能表达每个 Option[A] 的归属义务，不能表达 Option 整族的归属。族本身的归属与实例化后类型项的归属分别核验，不采用目标类型决定冒号作用层级的特例。

#### S-membership-completion

类型或分支的定义头确定它要满足的结构契约。定义处收集正文中唯一且兼容的 `static`／`fn` 实现和契约允许的默认值，一次核验所需的全部字段与证据。签名与实现可以在同一正文中分别写出。成员集合随正文结束而固定，重复定义按 [S-static-unique](#s-static-unique) 检查。

独立的 `F: C;` 只断言已有项 F 可按 C 使用。核验依据来自原声明、当前参数约束及已建立的视图。断言可重复，调整断言次序也不改变可用成员或其他项的类型。`type F { static x: Int = 1; }` 与 C 的字段同名，本身不足以使 `F: C;` 成立。对 `[A: Type] F[A]: C[A];`，检查器在前缀绑定的每个合法 A 下核验既有归属。

同一类型需要提供另一份结构时，可在原正文中定义带类型的具名值，例如 `static versioned: Versioned = Versioned { version: 1 };`。调用者按 `F.versioned` 传递这份结构。

#### S-data-not-structure

数据值不是函子或 Monad 等结构本身。

#### S-family-obj

`obj` 是结构契约中的普通字段。为 Option 提供的具名结构 `Option.monad: Monad` 显式取 `obj = X => Option[X]`，map、pure 和 bind 各自量化元素类型。使用该结构时，`Option.monad.obj(A)` 按定义展开为 `Option[A]`。若泛型契约需要保证 `obj` 与指定数据族一致，应通过共享的族参数或显式对应证据表达这项要求。

#### S-hom-not-fn

一般范畴的 Hom 未必是函数；不能把任意 morphism 组件直接当函数调用。

#### S-explicit-adapter

使用另一份结构时可以显式组装。[类型或函数解释](#s-interpretation)只在相应位置展开。已核验的子类型转换遵守原有规则。字段形状相似、存在转换函数或同名成员均不足以引入隐式转换。

#### S-structure-not-data-eq

类型项满足同一结构，或在该结构中相等，不推出它们定义的数据类型或实例相等。若结构 S 公开 `as Type = self.carrier;`，则 `p: Id[S, a, b]` 经 `congr_arg` 得到 `a.carrier ~= b.carrier`。第二阶段从 `p: cubical.Path[S, a, b]` 通过 `cubical.path_congr_arg` 得到 `a.carrier ~~ b.carrier`。两种证据都联系解释结果，不能代替定义相等。仅有载体相等也不足以恢复结构的其他字段相等。

### 作用域、默认值与可见性

`<:` / `:>` 只出现在类型或分支的定义头，没有独立补全体。独立归属判断按 [S-membership-completion](#s-membership-completion) 检查已有项。

#### S-container-scope

每个源文件默认是一个模块，顶层声明直接属于这个模块，无需显式的外层 module 包装。不同文件有各自的模块作用域；显式 module 用于在当前容器中继续组织嵌套声明，模块名使用小写。

包记录模块和声明的归属及依赖，调用者通过库公开的模块和声明复用它们。标准库包提供模块 `builtin`（保留单数拼写，不改名 `builtins`）、`cubical` 和 `os`。`builtin` 按第一阶段的内涵 MLTT 设计，直接声明基础类型、`Refined`、`Id`、`UniqueId`、`squash` 与过渡期公设 `funext`。第二阶段的 Cartesian-Minimal 立方路径操作和独立立方 `Id` 暂置于非预加载模块 `cubical` 中，未来完整立方内核落地后将迁回 `builtin` 并以定理无缝替换 `builtin.funext`。[cubical 模块](stdlib/cubical.md)

每个模块的外层默认作用域只预加载 [builtin.sp](stdlib/builtin.sp) 的公开名字与内建宇宙 `Type`，供应 `Int`、`Str`、`List`、`Id`、`refl`、`transport`、`symm`、`compose`、`congr_arg`、`Subsingleton`、`UniqueId`、`squash` 与 `funext` 等名字。`builtin` 再导出 `Id.refl`，裸名 `refl(a)` 与 `Id.refl(a)` 指向同一声明。`cubical`（实验特性）与 `os` 均不预加载，使用其中声明必须显式 `import cubical;` 或 `import os;`。

模块名 `builtin` 本身不在该外层默认作用域中；使用 `builtin.refl`、`builtin.Id` 等限定形式必须显式写 `import builtin;`。本地声明（模块顶层的 `type`、`static`、`fn`、`module`、`import`，以及内层 `let` 与参数）可以遮蔽预加载的裸名，不触发 `S-static-unique` 重复定义冲突；遮蔽后仍可通过 `import builtin;` 按 `builtin.<name>` 访问标准库原声明。实验性模块 `cubical` 通过 `import cubical;` 引入后，其导出的 `Id`、`refl`、`transport`、`symm`、`compose`、`congr_arg`、`Subsingleton`、`UniqueId`、`squash`、`funext` 与中缀 `~=` 在当前模块作用域中覆盖 `builtin` 的对应绑定。其余语法层固定展开的目标（如 `(:)` 与 `()` 指向标准库的零元组类型与值、`[]` 指向 `builtin.List`、`a ~~ b` 指向 `cubical.Path`、`A when C` 指向 `builtin.Refined` 与 `builtin.Unit`／`builtin.Empty`）保持指向标准库原声明，不因局部同名绑定改变。未来 `cubical` 迁回 `builtin` 后，`a ~~ b` 指向 `builtin.Path`。

模块项 `import p.q;` 按完整路径选择包所供应的模块或其中可见的声明，将末段名字 q 绑定在本模块。默认绑定私有，`pub import p.q;` 也把 q 导出。导入和再导出指向同一模块或声明，保留原所属包、模块、参数与原语身份。模块也可按自身完整路径再导出已声明的公开类型成员，如 `pub import builtin.Id.refl;`。该路径在本模块已收集的声明中解析。导出的可见域须在目标允许的范围内，同域名字冲突按 S-static-unique 检查。例如 `import builtin;` 绑定模块名 `builtin` 供 `builtin.*` 使用；`import cubical.Path;` 将 `cubical.Path` 绑定为局部名字 `Path`，`pub import cubical.Path;` 按同一原身份将其再导出。[包、库与模块](stdlib/README.md#包库与模块)

`module` 是没有实例成员的容器。`type`、`module`、`static` 和 `fn` 建立容器侧绑定，容器中可继续嵌套这些声明，没有固定的语法层数限制。`let` 是可执行结果块中的局部绑定，不得直接出现在文件顶层、模块体或类型体。模块层的值或类型别名使用 `static`。位于结果块中的容器侧绑定仍受外围词法作用域限制，可见性不能创建通向局部块的外部路径。

`field`、`property`、`method` 只能直接位于类型或分支，不能直接位于模块或结果块。嵌套容器按自身类别检查，外围类型不会赋予内部模块实例能力，外围函数也不会使内部模块允许 `let`；成员函数体或初值中的结果块则重新允许局部 `let`。

`fn` 是 `static` 函数绑定的语法糖：`fn f(x: A) -> B { body }` 与 `fn f(x: A) -> B = body;` 均对应 `static f: (x: A) -> B = (x: A) => body;`（块形式可视为 `= { body };` 的语法糖）。声明形式同样对应 `static f: (x: A) -> B;`；层级、泛型参数、可见性和递归绑定保持一致。它不是实例要求；实例函数要求写 `field f: A -> B;`。

`property` 必须有类型和定义体，`method` 必须有方法体。先确定独立 field 与分支，再在声明处的词法作用域中检查派生定义。此处 `self` 指向完整实例。对影响其他字段类型的定义，须先按 [S-member-specialization](#s-member-specialization) 检查依赖，不能假设正在形成的实例已经可用。普通函数 field 不注入 self。

实例证明要求使用普通 field。`field p: P;` 是证据值，`field p: () -> P;` 是零参证据函数。相应的固定证明可写为 `property p: P = proof;` 和 `method p() -> P = proof;`。派生证明可在布局封闭后引用 self，不独立参与对象相等。缺少证据时仍须补齐，不能当作公设。独立证明使用 `fn`／`static`，局部证明使用 `let`。

#### S-axiom

`axiom static name: T;` 在当前作用域中引入具有类型 T 的公设项，不要求也不接受实现体。T 必须是合法类型，名字、参数、宇宙与可见性仍须检查。`axiom fn name(x: A) -> B;` 声明对应的依赖函数项；调用仍按普通实参规则检查。它不产生定义归约方程，使用它得到的结论保留对该公设的依赖。

公设可直接位于模块、类型或结果块中。它属于容器侧名字域，不属于实例成员，不增加构造字段，也不引入隐式 self／Self。局部声明仍受词法作用域约束；类型中的公设不沿 `<:` / `:>` 继承，缺失时不向父类型回退，实例也不能回退访问它。

公设的分号已经完成声明；不能再用同名 static／fn 补定义。反过来，缺少实现的 static／fn、未完成的证明义务 或未解洞不会自动成为公设。已有证明迁移为 fn／static 时保留证明体，不能借迁移把它改成未经证明的假设。

生成可执行代码时，若从所选入口或要求生成代码的导出仍可能读取公设的值，必须报错。只出现在已擦除位置的公设保留在逻辑依赖中。

#### S-primitive

原语按标准库包、模块、所属类型（若有）、名字、声明种类和签名登记。标准库的 `builtin` 与 `cubical` 可以声明登记项。导入、透明别名和再导出保留所引用的原语身份。用户包内同名的模块或成员、未登记的签名和函数局部的原语声明均为静态错误。

`primitive type` 按普通类型声明绑定层级、参数与成员名。`Int` 与 `Str` 在 `builtin.sp` 中声明为 `primitive type`。类型正文可以包含成员签名和普通源码定义。`primitive fn` 的签名由内核提供实现，普通函数须按 [S-definition-completeness](#s-definition-completeness) 完成定义。类型标记只指定类型族的来源，每个 `primitive fn` 或 `primitive static` 按自己的完整身份和签名核对。族级操作在所属模块及本族成员的作用域中检查，自行绑定使用的层级和参数。类型头的层级、载体和端点只绑定在形成签名中。例如 `Id.refl(a)` 从 a 推断载体及其宇宙，无需给出另一个端点。原语成员与其他类型成员共用 [S-associated-function](#s-associated-function) 的归属和作用域规则。

`builtin.Id`、`cubical.Id` 与 `cubical.Path` 的形成规则均为：给定 `T: Type@<k>` 和 `x, y: T`，族应用的类型为 `Type@<k>`。显式宇宙注解须与此结果一致。引入与消去按对应族的内核规则检查；原语类型的正文不产生空记录构造或记录 η。两套 `Id` 各自登记 `Id.refl` 和 `Id.inductor`。立方路径的定义展开、归纳和计算见 [S-path](#s-path)。普通函数定义（例如常值路径）依照其正文计算。标准库的签名和接口见 [builtin](stdlib/builtin.md) 和 [cubical](stdlib/cubical.md)。

#### S-visibility

模块导入项及 `type`、`module`、`static`、`fn`、`field`、`property`、`method` 声明均可标注可见性，默认私有。`case` 继承所属类型的可见性，不单独标注 `pub`。来源修饰符写在可见性之后；公开用 `pub`，受限公开用 `pub(package.internal)`。`pub fn f` 对应 `pub static f` 的函数绑定。`let` 不接受可见性标注，不参与外部成员查找；需要导出的类型值使用 `pub static T = expression;`。导入名字或扩大公开范围不改变类型的原始所有权。

独立 field 的可见性限制构造、投影与模式中对字段名的使用。定义处可用私有字段重建值，域外可以用 `...` 忽略不可见字段，不能自行补写或提取它们。改变访问权限不改变该类型的[相等与重建](#s-equality)规则。

#### S-definition-completeness

`type T;`、`case C;`、`module m;` 都是完整的空体定义，等价于 `{}`，不等待后续补体。类型项归属及已建立的实例要求仍须检查。没有额外要求的普通 `type T;` 定义空记录；无值类型须显式写 `type T { cases {} }`。再次定义同名容器是重复定义。

普通 `let`、`static`、`fn` 的带注解声明缺少初值／函数体时，是待完成义务，必须在同一所属作用域内补上唯一且类型、参数、可见性兼容的定义。完整定义不得再次定义；内层同名绑定也不补全外层声明。识别成功不表示完整性成立。实例 field 的要求可以保留给实例构造或子类型补全，不能当成空实现；证明 field 遵守同样规则。`property` 与 `method` 必须在定义处给出实现，不能留给子类型。

缺定义总是提示补函数体或初值。只有原位置允许给 `fn`／`static` 加修饰符，且能确认该绑定的所有用途都会擦除时，才可建议在原关键字前添加 `axiom`。公开接口的调用方式未知时，只提示补定义。

#### S-member-defaults

`field name: T` 声明实例的一项独立组成，可以是数据、函数、类型或证明。`field name: T = e` 在省略实参时采用 e。构造者仍可提供其他合法值，子类型也可改写默认值。默认值不建立所有实例都满足的定义方程。field 不规定物理存储或可变性。

默认初值不得访问或捕获正在构造的实例及其成员，包括通过闭包、property 或 method 间接访问。它可以引用声明参数、外部常量、函数及其他完整值。字段类型仍可依赖其他字段。选定最终值后须重新核验依赖类型与证明。作用域中的同名函数不会自动填充实例 field。

#### S-member-specialization

只有继承来的独立 field 可以特化。对每个继承要求，先实例化父类型参数，再按下列规则决定当前类型的独立组成。普通类型和分支使用同一规则。

1. 省略声明时继承原 field 及其默认值。用兼容的 field 改写默认值后，它仍是独立组成，后代可以继续特化。
2. 同名 property 给出固定值定义，同名 method 给出固定函数定义。以 [S-member-lookup](#s-member-lookup) 展开后选取的值检查原要求，不将隐式接收者计入要求的参数。签名必须兼容，不能缩小可见性、收窄函数输入或丢失依赖约束。使用 [S-variance](#s-variance) 允许的转换时也须满足路径一致性。
3. 特化取代原默认值，移除当前类型中这一项独立构造要求。此后该成员在这条继承链上固定。不得以 field、property 或 method 重开、遮蔽或重复实现，即使再次写出相同定义也拒绝。其他子类型可以分别实现仍开放的父要求。
4. 所有依赖该成员的字段类型、默认项和证据都要代入选定的实现并重新检查。例如将 `field Element: Type;` 特化为 `property Element: Type = Int;` 后，`field value: Element;` 需要 Int 实参。若形成字段类型必须先取得尚未形成的实例或假设待证结论，则拒绝。

派生成员必须保持当前视图下的相等。取 property 值（包括取得绑定函数）须纯且可证终止，不能借助构造中的 self、未解洞或运行时效果。检查包括经父视图转换、其他派生成员和普通函数的传递依赖。仅把循环包在闭包中不构成终止证明。函数的调用与取值分别检查，调用进入类型、证明或纯全计算时同样需要纯性与终止性。可证明减小的递归仍依通常的递归规则检查。

[面积与正方形](conformance/cases/dynamic/ok/square-area.sp)中，Rectangle 将 area 固定为宽乘高。Square 可以再将 width 和 height 固定为 side，但不能改写 area。[读取器](conformance/cases/dynamic/ok/reader-specialization.sp)中，Reader 的 read 是可配置的函数 field，StoredReader 用读取 stored 的方法固定它。父类型的 read_twice 从 Reader 视图读取该函数。

#### S-parameter-constraints

`x: A` 引入项参数，`B <: A` 引入有上界的类型参数，`B :> A` 引入有下界的类型参数。关系证据参数写 `_: (A <: B)`。这些约束不向全局注册关联，也不与普通归属混同。

以本次声明的参数为主语时，`where` 判断与参数组内的约束共同限制合法实参。例如 `type F[T] where T: Type, T <: Base, F[T]: C` 要求每个实参都属于某个宇宙且满足上界 Base。检查 F 的定义时可使用这些前提，应用 F 时须逐项核验。它们不会给实参类型新增关系。

#### S-where

`type`／`case` 的 `where` 在声明的层级与参数作用域内解析。每条判断的主语须解析到本次声明绑定的参数，或当前类型／分支本身。参数按 [S-parameter-constraints](#s-parameter-constraints) 检查。当前定义用本地名及按声明顺序给出的自身参数指代，如 `F[T, U]` 或 `case Cons[k: Nat]` 中的 `Cons[k]`。省略层级组时沿用当前声明的层级参数。显式实参须对应当前定义，不能借此约束其他实例、未应用的族或无关的已有类型。例如 `type A where B <: C` 中，若 B 是外部类型，则拒绝该声明。

以当前定义为主语时，判断是定义必须满足的义务。检查器先收集参数约束，再在这些前提下核验当前类型项的归属和子类型关系，列表顺序不改变判断的角色。当前定义的义务不能充当其自身的证明。

### 关联完整性、一致性与所有权

#### S-relation-completeness

用户在 `type` 或 `case` 的定义头声明子类型关系。标准精化记录另有 [S-refinement](#s-refinement) 规定的投影关系。简写 `type Child <: Parent` 与 `type Child where Child <: Parent` 建立相同的检查义务。`Child <: Parent` 与 `Parent :> Child` 都表示 Child 可按 Parent 使用。关系必须由继承或已有的 field、合法默认值、派生成员和所需证据满足，否则报 `E_RELATION_INCOMPLETE`。不能用丢弃源观察的任意函数充当子类型。

`Child <: Parent` 在定义 Child 时继承 Parent 的实例契约。先检查 [成员特化](#s-member-specialization)，只有仍然独立的 field 进入 Child 的构造要求。`Parent :> Existing` 不能给已定义的 Existing 增加必填字段或改写既有定义。可用 Existing 已有的兼容 field、property 或 method 满足 Parent 的 field，只有缺项时才可用 Parent 的合法默认值。两种写法均须保留已固定的定义。沿 `:>` 建立的父视图也不能在后代中重开固定成员。

先解析透明别名并归一化方向。目标为普通父类型时，子类型可以是普通记录或归纳类型；目标为归纳根时，子类型必须归纳，并覆盖父根的分支。普通类型不能直接把另一个归纳根当作父类型，应指向其具体分支。cases 中指向所属家族索引的子句仍由 S-index 检查。

这不破坏传递性：若定义头给出 `Tagged <: Message.Ping`，且 `Message.Ping <: Message`，则 `Tagged <: Message`，泛型约束 `[T <: Message]` 可由 Tagged 满足。查询已有关系不同于在定义头新增关系。`<:` / `:>` 不隐含调用父类型构造器。

| 子类型形状 | 父类型形状 | 定义头关系 |
| --- | --- | --- |
| 普通记录／普通分支 | 普通记录／普通分支 | 核验父类型的实例 field 要求 |
| 带 cases 的类型 | 普通记录／普通分支 | 每个可用分支都满足父类型的 field 要求 |
| 普通记录／普通分支 | 带 cases 的根 | 不能直接声明；应指向其具体分支 |
| 带 cases 的类型 | 带 cases 的根 | 核验子类型全部分支均被父根覆盖 |

`type Box[T] where Box[T]: Named, Box[T] <: Container[T]` 分别检查类型项的 Named 归属与实例到 Container[T] 的关系。每条判断的主语由该条显式给出，前一条的目标不会成为下一条的主语。改变书写方向不改变正文属于哪个类型，也不为已有实例补加存储 field。

已建立的关系使源值可按目标契约使用。内核没有原生子类型：源类型 S 与期望类型 T 都已确定，且二者定义不相等时，检查边界插入 `coerce_{S <: T} : S -> T`。对 T 的每个独立 field，按已核验的成员对应从完整 S 值投影字段、求派生值或取得绑定函数，必要时采用合法默认值或按 S-variance 提升。T 自己的派生定义不传参。例如 `s: StoredReader` 的转换展开为 `Reader { read: s.read }`，不会先调用 `s.read()` 或重新采用 Reader 的默认值。转换结果不提供恢复隐藏源类型的能力。统一只求解类型相等，不把 `<:` 当成待解元变量的约束。绑定注解、实参检查与返回类型检查中的向上使用都须有已核验的关系，不能把显式组装另一结构的函数自动当作关联。

关系保持相等：S 下相等的值经同一条 coercion 后在 T 下相等，反方向不成立，见 S-equality。直达 coercion 与复合 coercion 必须定义相等或有已核验的相干性证据，见 S-path-coherence。

#### S-path-coherence

同一起点、终点和参数实例化的所有 coercion 必须属于一个已证明的语义等价类。菱形本身不被禁止。基础记录投影的复合应当定义相等；归纳容器上的结构递归 coercion 只保证命题相等，其相干性证据在定义关系时检查。第一阶段可为每个输入 x 给出两次转换结果在目标视图下的 `Id`。缺少这条等价时报阻断构建的 `E_PATH_COHERENCE`。

同一类型项经不同归属到达同一目标视图时也遵守这条规则。若 `One <: Label`，`type X where X: Label, X: One;` 同时要求直接构造的 Label 与从 One 投影的 Label 一致。若两边分别采用 `n = 0` 和 `n = 1`，则[拒绝](conformance/cases/static/reject/where-conflicting-projection.sp)。可以给出[共享的 static 实现](conformance/cases/static/accept/where-shared-projection.sp)，也可以只声明 `type X: One;`，再用 `X: Label;` 检查已有投影。同一归纳根下的[互斥分支](conformance/cases/static/reject/where-conflicting-branches.sp)不能同时成为该类型项的归属。

比较的是 coercion 产生的 field、默认值、派生定义和绑定接收者后的函数值。同一要求经多条路径到达时只保留一份一致解释。另一条仍开放的路径不能重开已固定的成员。未解洞不能充当一致性证据。不得用最短路径、声明顺序或先找到的子句绕过检查。

#### S-variance

`type` 与 `case` 的泛型参数默认**不变**（不写变型标记时，即使参数只出现在协变或逆变位置，也不会在不同参数实例间插入隐式 coercion）。要允许参数沿子类型关系提升或逆转，必须在声明头显式标注：`+A` 声明协变（`A <: B` 推出 `F[A] <: F[B]`），`-A` 声明逆变（`A <: B` 推出 `F[B] <: F[A]`）。变型标记只出现在 `type`／`case` 声明头的参数位置，不出现在 `fn`、`property`、`method`、`field` 或函数／lambda 参数组中。

检查器依据成员的极性核验声明的 `+`／`-` 标记：

- **协变（正）位置**：结果位置、元组与依赖对的分量、`Id` 的载体、第二阶段 `Path` 的载体、只读 `field` 和 `property` 的结果位置、`method` 的返回位置，以及归纳分支中对应的正位置。
- **逆变（负）位置**：函数（包括函数值 property）与 `method` 的显式／隐式参数位置（包括函数型证明成员的输入参数，如 `field prop: (x: A) -> P(x)`），在负位置嵌套时极性反转（负中负为正）。
- **不变位置**：未标 `+`／`-` 的泛型参数实参位置、受 `case` 索引等式约束的索引参数位置（如 `Vec[+A, n: Nat]` 中的 `n`），以及未来可能引入的可变位置。

同一参数声明为 `+A` 却出现在负位置或不变位置，或声明为 `-A` 却出现在正位置或不变位置，均静态拒绝。

已核验的 coercion 按类型构造提升：

- 非依赖函数与依赖函数采用参数逆变、结果在代入后协变。依赖函数要求所用 coercion 的复合保持定义相等。
- 元组与依赖对的各分量协变，依赖分量在代入后协变。
- 对 `p: Id[A, x, y]`，第一阶段沿 `c: A -> B` 的提升是 `congr_arg(c, p): Id[B, c(x), c(y)]`。当 p 为变量时，该项保持中性；恒等提升与复合提升只满足由 `Id.inductor` 逐项证明的命题级相等，不构成定义级复合。因此在依赖函数变型和 `S-path-coherence` 中，第一阶段的 `Id` 提升与递归 `+A` 归纳容器处于同一档位（不提供定义级复合）。第二阶段将 `Id` 升级为带面信息的立方内核表示并配备满足 η 的原语提升 `ap_id` 时，可将其升级为定义级恒等与复合。
- 第二阶段的 `cubical.Path[A, x, y]` 对载体协变，`coerce(p) = @i => c(p@i)`，端点随之变成 coercion 后的端点。
- 记录按父视图的独立 field 给出对应值，包括特化产生的值，具有定义级 η。
- 标明 `+`／`-` 的归纳容器沿构造子做结构递归。递归 coercion 满足命题级 η，不自动成为定义相等。未标 `+`／`-` 的参数保持不变，不产生隐式 coercion。

检查器不从未标注参数的出现位置或索引反推容器的协变／逆变关系。

变型与路径一致性仍登记为 `documented`。[声明头检查](conformance/README.md#声明头检查)只核验可从本地声明直接判断的条件，未实现变型极性检查、路径相干性或证明检查。

### 泛型与索引

#### S-generic-placement

泛型参数归属声明位置。父类型参数写在 `X[A].L`；分支类型自己声明的参数写在该类型名之后。`Fin[n: Nat]`、`Vec[A: Type, n: Nat]` 与 `Expr[A: Type]` 直接声明参数／索引，不用箭头伪装未绑定参数。

分支使用外层绑定的参数；显式指向所属族的索引会约束该分支可出现的实例。例如 Vec[A,n] 中的 `case Nil <: Vec[A, nat_zero]` 要求 n 与 nat_zero 相符。分支自有参数仍写在分支名后，例如 `case Cons[k: Nat] <: Vec[A, nat_succ(k)]` 对应路径 `Vec[A, nat_succ(k)].Cons[k]`。部分路径 `Vec.Cons` 可由构造字段或期望类型补齐参数；这是推断，不是将参数移动为 `Vec.Cons[A,k]` 的别名。匹配分支时可用这些等式细化外层索引。

#### S-generic-inference

声明头的 `[]` 与一等隐式函数类型 `[A: Type] -> B`／`[A] -> B` 绑定隐式参数，`()` 绑定显式参数。两者均可接收类型或值，后续参数及结果类型可依赖前面的绑定。隐式参数组中省略约束时由上下文推断，不默认补成 `Type`；checking 模式下，期望类型为 `[A] -> B` 时可在外层自动插入对应的隐式 lambda 抽象，显式书写时使用 `[A] => e`。调用者可以省略整个隐式实参组，也可以用后缀 `f[T, value]` 按声明顺序逐项补传。每个补传的实参都须满足对应参数在前序代入后的约束。独立的 `[...]` 仍按 S-list-literals 解释。

推断发生在应用处。省略的隐式实参与位置上的 `_` 产生待解变量，由显式实参的类型、接收者和期望结果类型提供约束。约束不足时，该次应用需要位置补传或类型注解。约束矛盾时拒绝该次应用。即使某个参数只能由调用者给出，其声明也合法。例如 `fn choose[flag: Bool](x: Int, y: Int) -> Int { if flag { x } else { y } }` 可用 `choose[true](1, 2)` 调用，省略为 `choose(1, 2)` 时无法确定 flag。`@{}` 创建独立的未完成目标，按 [S-holes](#s-holes) 检查。

推断只使用局部约束，不按名字或导入顺序搜索结构，也不假设能从 `F.obj(A)` 反推出 F 或 A。隐式的值参数可用于计算，参数分组本身不决定擦除。显式选择操作的结构值也可作为普通参数，如 `app_zip(F)(x,y)`。普通参数没有自动柯里化，这里第一步必须确实返回函数。

推断让实际参数与期望类型共同提供约束，并保留显式补充方式；不导入 typeclass、trait 或默认值规则。依赖匹配、统一算法和泛化边界见[后续目标](proof-goals.md)。

#### S-index

cases 中的 `<:` 可以明确所属家族的索引，如 Fin[n: Nat] 中的 `case Zero[k: Nat] <: Fin[Nat.Succ { previous: k }];`。在 `where` 中写成 `Zero[k] <: Fin[Nat.Succ { previous: k }]` 也按分支注入检查。其他目标适用 [S-relation-completeness](#s-relation-completeness)。索引约束的最终核心展开仍见待定设计。

没有显式指定所属实例时，使用所属类型当前已固定的参数；不能根据分支参数的名字或位置猜测家族索引。无法确定时须显式给出，矛盾或歧义的所属实例均拒绝。表达式注解或构造位置写错索引同样不合法，不再使用分支专用的 `->` 返回注解。

### 宇宙与证明

#### S-universe

本节用 A 表示展开[类型解释](#s-interpretation)后的注解。例如在 `s: Schema` 且 Schema 声明 `as Type = self.carrier;` 时，`x: s` 对应的 A 是 `s.carrier`。层级约束作用于该投影的结果。

源码使用单一分层宇宙 `Type@<u>`，统一容纳数据、类型族、命题与证明证据，不再设置独立的 `Prop` 宇宙。显式层级实参沿用 `@<...>`，声明层级参数写在关键字后，例如 `fn@<u> f`、`type@<u> T`。省略层级实参组表示待推断，不默认填 0。`Type`／`Type@<u>` 是语言内建的宇宙形成构造，不由 `builtin.sp` 的 `primitive static` 声明；在词法上 `Type` 仍是普通名字（不作硬关键字），其内建宇宙含义由名字与类型检查确定。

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

保留非累积的层级政策：不会因为一个类型位于某层就隐式把它提升或降低到另一层。

#### S-builtin-mltt

对 `A : Type@<u>` 与 `B : A -> Type@<v>`，依赖函数与依赖对都在 `Type@<u \/ v>`。在良构上下文中，应用 `f(a)` 或 `f[a]` 的结果类型为 `B(a)`。依赖对 `(a, b)` 要求 `b : B(a)`；对 `s` 投影得到 `s.0 : A` 和 `s.1 : B(s.0)`。替换须避免变量捕获，转换在已检查类型之间使用定义相等。空类型、单元、二元和、布尔、自然数、列表与良基树各自的动机可以进入独立层级的 `Type`。严格正的 W 构造子给出标签及其按标签索引的直接子树。对 W 作归纳时，每个子树有自己的归纳假设。第一阶段使用内涵同一类型 `Id`，动机可取任意 `Type@<v>` 中的类型。[类型、构造与消去器](stdlib/builtin.md#mltt-基础)

#### S-id

对于 `A: Type@<u>` 和 `a, b: A`，`a ~= b` 默认形成 `builtin.Id@<u>[A, a, b]: Type@<u>`。在显式 `import cubical;` 的模块中改用 `cubical.Id@<u>[A, a, b]`，见 [S-path](#s-path)。以下规则对选定的同一类型族成立。`refl(a)` 见证 `a ~= a`。给定动机 `C: (x: A, q: Id[A, a, x]) -> Type@<v>`、`d: C(a, refl(a))` 和 `p: Id[A, a, b]`，消去式 `Id.inductor[A, a, b](C, d, p)` 具有类型 `C(b, p)`。动机可以同时依赖另一端点和证据。

反身计算 `Id.inductor[A, a, a](C, d, refl(a)) ≡ d` 是内核的定义等式。由 `Id.inductor` 定义的 `transport(F, Id.refl(a), v) ≡ v` 在任意依赖族上成立，也适用于开放项。`≡` 是检查器的转换判断。持有 `p: a ~= b` 可以沿 p 运输，不能据此让转换检查器直接把 a 和 b 视为定义相等。

`Id` 的消去遵循上述 `Id.inductor`。依赖匹配必须能展开为合法消去，不能仅凭两端已固定为 a 就把任意 `p: a ~= a` 替换为 `Id.refl(a)`（K）。例如，即使正在消去一个自环，`Id.inductor` 的动机也要对任意 `x: A` 和 `q: a ~= x` 成立。全局相等证明唯一性（UIP）、证明无关性与自动擦除均无此规则依据。`UniqueId` 是库级谓词，只在给出 `UniqueId[A]` 证据时通过 `builtin.squash` 构造 `p ~= q`。第一阶段同时以显式公设 `builtin.funext` 提供函数外延性，保留对公设的逻辑依赖，待第二阶段由 `Path` 推导的定理无缝替换。[固定另一端点的反例](conformance/cases/static/reject/id-fixed-endpoint-motive.sp)

#### S-path

第二阶段作为实验特性在第一阶段的全部规则上增加 Cartesian 立方路径，暂置于非预加载模块 `cubical` 中（须显式 `import cubical;`），未来整体迁回 `builtin`。`a ~~ b` 固定形成 `cubical.Path@<u>[A, a, b]: Type@<u>`，按该原语族的定义等式展开为 `@i -> A@[i = 0 => a, i = 1 => b]`。`cubical.Path.refl(a)` 是常值路径 `@_ => a`。对于 `p: a ~~ b`，`p@0 ≡ a`、`p@1 ≡ b`。`@i => t` 的两个端点都须通过定义相等检查。[结构维度](dimensions.md)

`Id` 与 `Path` 有不同的消去器。维度投射要求路径或其他维度函数。在 `cubical` 迁回 `builtin` 之前，`cubical` 模块内部维护一套与 `builtin` 接口完全一致、但具备 Kan 结构的独立同一类型族 `cubical.Id`（含 `refl`、`Id.inductor`、`transport`、`symm`、`compose`、`congr_arg`、`Subsingleton`、`UniqueId`、`squash`）。显式 `import cubical;` 后，`cubical` 的上述声明与 `~=` 在当前模块中覆盖 `builtin` 的对应绑定；未引入 `cubical` 的模块仍使用 `builtin.Id`。`cubical.id_to_path` 与 `cubical.path_to_id` 是 `cubical.Id` 与 `cubical.Path` 之间的显式库函数，分别通过 `Id` 运输和沿路径在族 `x => Id[A, a, x]` 中运输定义，并由此证明普通定理 `cubical.funext`（不再依赖公设）。类型检查既不隐式插入这两个桥接函数，也不将 `builtin.Id` 与 `cubical.Id` 定义等同。迁回 `builtin` 后，第二阶段须保持第一阶段的良类型项及其定义等式，包括 `Id.inductor` 的反身计算，并无缝以 `cubical.funext` 替换 `builtin.funext` 公设。[cubical 源码](stdlib/cubical.sp)

声明头的 `@<u, v>` 只绑定宇宙层级，与名字后的 `[]` 和 `()` 项参数分开。引用处用 `@<...>` 实例化；省略时层级待推断，并且不会被读成维度投射。`static@<u> X = @i => x;` 时，`X@<0>` 指定层级，结果仍是路径；`X@0` 投射到端点 0；`X@<0>@1` 先定层级再投射。

维度表达式只有端点 0、1 和维度名字。表面 `@[...]` 只接受这些名字上的端点等式，以及它们的 `&`／`|` 组合。内核另使用对角 cofibration `r = s` 支持同端点 Kan 退化；该约束不进入源码面条件。第二阶段选定的 Cartesian-Minimal 含 `coe`、`hcom` 与宇宙上的 `fhcom`。`V`／`Glue`、单价性和全局 UIP 均不在这组规则中。`cubical.path_transport` 和 `cubical.Path.inductor` 的反身计算分别由 `cubical.path_transport_refl` 与 `cubical.Path.inductor_refl` 给出路径见证，通用情形不进入定义归约。`cubical.UniquePath` 是库级谓词。同端点路径之间的路径只在给出 `UniquePath` 证据时通过 `cubical.path_squash` 构造，两条路径 p、q 按定义相等时，`cubical.Path.refl(p)` 可直接见证 `p ~~ q`。[路径不自动定义相等的案例](conformance/cases/static/reject/path-proof-relevance.sp)。各类型构造上的 Kan 计算见[证明系统设计目标](proof-goals.md)。

在反身路径上，`cubical.path_transport_refl(F, v)` 给出从 `cubical.path_transport(F, cubical.Path.refl(a), v)` 到 `v` 的路径。即使 `F` 是常值族，转换检查也没有把这种运输全局归约到 `v` 的规则。内核的同端点 `coe` 方程见[维度规范](dimensions.md#s-boundary-scope边界的绑定与形成)。

维度的结构参数约束、边界绑定和相容性、抽象检查、多维部分应用及计算规则集中定义在[结构维度规范](dimensions.md)。其中 `S-dimension-context`、`S-boundary-scope`、`S-boundary-compatible`、`S-dimension-intro`、`S-dimension-apply` 和 `D-dimension` 均已记录，尚未声明内核覆盖。维度不能作为普通值绑定、返回或保存；路径与立方体值可以。

#### S-eq-refl

`refl(a)` 构造 `Id[A, a, a]`。默认使用 `builtin.Id.refl`，显式 `import cubical;` 后使用 `cubical.Id.refl`。两个族的反身计算规则一致，证据不可混用。

将 `refl(a)` 检查为 `Id[A, a, b]` 时，a 和 b 须在比较类型 A 下定义相等。第二阶段将 `cubical.Path.refl(a)` 检查为 `cubical.Path[A, a, b]` 时也要求两端定义相等。本稿采用函数应用、显式定义与纯局部 `let` 绑定的展开、字段投影、合法匹配和结构递归的计算规则，以及当前类型视图中的记录／元组 eta。含效果的 `let` 绑定不参与定义展开。重建须逐项保留 [S-equality](#s-equality) 所定的分支与全部独立 field，包括私有 field。每项与原投影定义相等时，重建的记录或分支才可用此 eta 规则。不能由此恢复子类型额外 field。证明 field 仅有命题相等时须使用对应证据，不能把它升级为定义相等。`property` 与 `method` 不进入重建。其纯定义可以按接收者展开，不能把默认初值当作任意实例的定义。

这些规则不把任意“观察相同”、路径证明或外部定理自动登记成归约。函数 field 按该字段的值使用，不能把某个实例的函数值展开成所有实例的方程。归约系统的形式化、终止性和内核实现是[证明系统设计目标](proof-goals.md)，示例证明体不是内核验证结果。

#### S-equality

相等在确定的载体类型 T 下判断。`x ~= y` 对应 [S-id](#s-id) 选定的 `Id[T, x, y]`，`x ~~ y` 对应第二阶段的 `cubical.Path[T, x, y]`。证明中的 `x ~=_T y` 是注明载体的数学记号。两种源码写法都从操作数及期望类型确定 T。若存在不同解释而无法唯一确定，须用带类型的绑定明确两侧视图或写出类型族的完整应用。

若 `S <: T` 且 x、y 在 S 下相等，则它们经 `coerce_{S <: T}` 后在 T 下也相等；T 下相等不推出 S 下相等。coercion 不修改被投影前的源值。普通记录比较 T 的全部独立 field，包括私有字段、函数和证明。归纳类型还须保留该根下的分支，并比较对应分支的全部独立 field。可见性只决定谁能使用名字，同一 T 下的相等不随调用位置变化。`property` 与 `method` 按定义从这些分量计算，不独立参与比较。父视图不比较子类型额外 field，但必须比较转换为父 field 的派生值。例如 StoredReader 只需比较 stored，Reader 则比较 read 的函数值。Unit 没有 field，所有 Unit 视图相等。类型项在结构类型中相等，不推出其名义数据类型相等。

函数 field 按普通函数值比较，代码地址和隐藏接收者的名义类型均不参与比较。第一阶段可将函数之间的 `Id` 沿求值映到具体参数上的 `Id`，并由过渡期公设 `builtin.funext` 从逐点 `Id` 构造一般函数 `Id`（不引入额外定义归约）。第二阶段 `cubical.function_path_from_pointwise(h) = @i => x => h(x)@i` 将逐点路径提升为函数路径，再经 `cubical.path_to_id` 将 `cubical.funext` 证明为无公设的普通定理。`==` 按作用域解析为普通运算符，含函数 field 的记录不会因此获得一般运行时相等判定器。依赖 field 须先对齐类型。

该相等必须满足自反、对称、传递与合同性：接受 T 的合法观察／函数必须把 T 下相等的输入映射到结果类型下相等的输出。不能经隐藏子类型测试、向下恢复、类型反射或不一致的 coercion 重新观察父相等忽略的信息。派生成员的合同性由其定义对当前视图相等的保持给出。例如 `Flag` 只有一个私有字段 `bit: Bool`，公开属性 `enabled` 返回它。字段不同的两个 Flag 在模块内外都不能用 `refl` 判等。隐藏字段名不会使它们变成同一个值。[重建](conformance/cases/static/accept/private-field-reconstruction.sp)与[反例](conformance/cases/static/reject/private-field-equality.sp)分别检验这两点。依赖替换必须保留比较类型，不能把父相等当成更精细类型中的替换证据。

#### S-refinement

对 `A: Type@<u>` 和 `P: A -> Type@<v>`，[标准库记录](stdlib/builtin.sp) `builtin.Refined[A, P]` 保存 `value: A` 及 `valid: P(value)`。用 `.value` 显式取得基础值，用 `.valid` 直接取证据。P 可以携带任意数据，只有选择了函数族才需要调用该字段，例如 `Refined[Int, x => (() -> Int)]`。源和目标已确定时，标准记录具有派生关系 `builtin.Refined[A, P] <: A`，其 coercion 定义为 `r => r.value`。透明别名、原语及归纳基础类型均适用。嵌套精化每层投影一次，可满足泛型上界并与其他关系复合。所有路径须满足 [S-path-coherence](#s-path-coherence)。在 `r` 自身视图中选择 `r.valid` 读取本层证据，按上界使用成员时先取得上界视图。默认匹配仍查主语自己的静态类型。该关系依据标准记录的声明身份。

前缀 `when (C1, …, Cn)` 在当前环境中形成条件成功的证据类型。按 [S-if](#s-if) 展开同一条件列表，成功叶取标准库的 `Unit`，失败叶取标准库的 `Empty`。显式模式直接匹配主语，裸条件按静态类型展开默认匹配规则。所有进入类型的计算（含主语、构造头、默认委托及后续条件）须纯且可证明终止。使用处的同名绑定不会捕获展开所引用的标准定义。显式模式的 `let` 和索引精化只在该项的成功臂中可用，包括后续条件。持有整组证据不会将内部名字引入外层。

后缀 `A when (C1, …, Cn)` 在新绑定 `self: A` 下形成同一个证据类型，再与基础值组成一层精化记录。前缀条件中的 `self` 引用已有的词法绑定。例如在有接收者的成员里，`when (self.enabled)` 测试该接收者。`Unit when C` 的条件中 `self: Unit`，形成的记录有 `.value` 和 `.valid` 两个字段。`(A when C1) when C2` 形成两层，外层的 `self` 可以观察内层的 `.valid`。

给定 `b: Bool`，`h: when (b)` 要求 b 匹配[标准库](stdlib/builtin.sp)的默认模式 `Bool.True {}`。`when (true)` 归约为 `Unit`，`when (false)` 归约为 `Empty`。`Refined[Bool, b => when (b)]` 与 `Bool when (self)` 定义相等。[默认匹配](#s-default-match)与[类型解释](#s-interpretation)相互独立。标准库的 `Bool` 没有声明类型解释，因此 `h: b` 和 `Refined[Bool, b => b]` 都会报错。

```text
when (C₁, …, Cₙ) ≡ if C₁, …, Cₙ { builtin.Unit } else { builtin.Empty } : Type@<0>
A when (C₁, …, Cₙ) ≡ builtin.Refined@<u, 0>[A, self => when (C₁, …, Cₙ)] : Type@<u>
```

当 `A : Type@<u>` 时，由 [S-universe](#s-universe) 的 `u \/ 0 = u` 得 `A when C : Type@<u>`。匹配成功时证据类型归约为 `Unit`，确定失败时归约为 `Empty`。尚不能决定的匹配保持中性。类型族直接写成 `Refined[A, P]`，`when` 不隐式调用 P。布尔同一类型 `b ~= true` 和路径类型 `b ~~ true` 均与匹配得到的证据类型有别。

固定 A 和 P 时，`value` 相等不足以使不同的 `valid` 定义相等。构造记录之间的 `Id` 时须先沿基础值的 `Id` 运输，再比较两份证据。第二阶段的记录路径有相应的路径运输要求。对于 `when`，可按同一次匹配（归纳主语用归纳依赖消去，整数字面量主语用 [S-match](#s-match) 的原语字面量消去）在两个分支分别证明证据类型满足 `builtin.Subsingleton`。此性质不引入定义级证明无关性，也不单独授权擦除。擦除还须证明保留程序的可观察行为。例如 `Refined[Int, x => Int]` 的两个值即使基础整数相同，程序仍可读出不同的 `.valid`。

#### S-condition-evidence

`if h: C` 在成功分支绑定 `h: when (C)`，在失败分支绑定 `h: when (C) -> builtin.Empty`。原条件在引入 h 之前解析。可以传递、存入记录或返回 h，只要结果类型在其使用处良构。默认匹配成功的证据描述该匹配的结果。取得被匹配记录里的证据字段须用投影或显式字段模式。

对求值一次后保存的主语 s，取 `F(v) = when (p = v)`，取普通匹配的结果族 `R(v)`。依赖消去使用动机 `M(v) = (F(v) -> F(s)) -> (F(s) -> F(v)) -> R(v)`。匹配臂按该臂中的 v 检查结果。对 `M(s)` 的结果依次应用两个恒等函数，得到 `R(s)`。在成功叶，前向函数作用于 `()` 得到 `F(s)`。在失败叶，反向函数给出 `F(s) -> Empty`。嵌套模式按实际决策树消去到能确定该模式成败的叶，原语整数字面量使用 [S-match](#s-match) 的残余消去。反证可以应用于同条件的正证据，得到可用空匹配消去的 `Empty`。要以它证明另一个判定（例如普通函数 `not` 的结果），还需相应的证据转换。

对 `if h: (C1, …, Cn)`，每一步都在此前成功臂中确定该步的结果族。令该步的 F 在成功时返回余项的证据类型，在失败时返回 `Empty`。沿成功路径复合前向函数，在最后一步提升 `()` 得到整组证据。沿任一失败路径逐步限制整组证据，直到第一次失败得到 `Empty`。公共 `else` 因而得到整组的一个反证。未执行项的结果和成功模式绑定均不可用于公共失败分支。

单次运行条件可以有作用，证据只提及保存的稳定结果。在具名列表中，首项先保存主语，其后各项须能在前序成功模式下进入整组证据类型。将有作用的后续计算置于嵌套 `if` 的首项，可以保留原来的短路位置。普通无名列表仍允许有作用的后续项，已到达的成功臂可以逐项使用稳定结果。只有在公共环境中良构的整组类型才产生公共反证。

`match s { p₁ => …, p₂ => …, _ => … }` 按源码顺序为第 i 臂提供 `when (pᵢ = s)` 及每个 j < i 的 `when (pⱼ = s) -> Empty`。反证关闭于相应模式的局部绑定之上。兜底中可用 `_` 作为证据实参取得前面各模式的反证。所有证据须从该静态视图的合法匹配导出。

在目标和稳定主语均已确定后，下列规则生成由内核按普通项检查的证据。优先级依次为 `Unit` 的规范值、直接证据、其余结构构造。

1. 目标定义归约到标准 `Unit` 时取 `()`。否则先取类型与目标定义相等的现成证据。候选来自可见的函数参数、局部绑定、当前分支事实及可见标准精化值的条件证据 `.valid`。类型和主语按 [S-eq-refl](#s-eq-refl) 比较，包括纯局部别名及透明定义。
2. 缺少直接证据时，可将独立条件的正证据按列表顺序组合，或从成功列表中取出在目标作用域内独立良构的分量。对于依赖前一模式绑定的余项，只能在该绑定可用且指向同一主语的成功路径下构造或提取。一个组的反证不能拆为各项反证。
3. 若透明定义展开为以条件列表选择标准 `true`、`false` 的 Bool 测试，可用同一决策树在该测试的正证据与列表正证据之间转换。例如 `byte_range(x)` 的两个比较分别成功时可补出 `when (byte_range(x))`。[普通布尔消去的组合与提取](conformance/cases/static/accept/refinement-evidence-combinators.sp)展示对应证明项。
4. 目标为 `Empty` 时，可将已知反证应用于同条件的正证据。每一步只使用目标及局部证据中出现的有限条件结构。展开透明定义遵守纯性与终止性，拆分只访问已有组，组合只构造目标的子式，同一目标和候选组合不重复尝试。算术蕴含或新的领域定理通过显式引理提供。
5. 同一优先级有多个候选项时，按定义相等合并。仍有多个不同的项则报告歧义，调用者可以传具名证据或显式构造 `.valid`。组合和提取均生成证明函数，不将逻辑等价登记为定义相等。只有正证据及其反证等规定的目标使用这项搜索，任意数据型字段由程序给出。

经过函数边界后，组合证明可以重新消去纯且可证终止的条件。原控制流仍先保存已到达的主语和委托结果。生成的类型或证明只能引用有作用计算的稳定结果，不能重跑原调用、提前执行短路的后续项或假定证据一定擦除。

#### S-refinement-intro

检查项 t 时，先保留已满足期望类型的项及其原证据，再尝试已核验的向上转换。若期望类型已确定为标准 `Refined[A, P]`，则将源项只求值一次，取得可按 A 使用的基础值 x。若 `P(x)` 归约到 `Unit` 或能按 [S-condition-evidence](#s-condition-evidence) 构造目标条件证据 h，则补出 `{ value: x, valid: h }`。期望未知时保留源类型。显式记录构造逐字段检查，也适用于携带普通数据的 P。

例如将 `b: Int when (self >= 0, self < 256)` 返回为 `Int when self >= 0` 时，投影 `b.value`，从 `b.valid` 得到同一整数的第一项证据，再构造目标记录。该检查依赖具体的目标和证据，不向子类型关系登记两个谓词间的蕴含。显式嵌套投影到内层精化时直接返回该层，保留其原有证据。

#### S-refinement-pattern

若当前位置的期望类型展开别名后为 `R = builtin.Refined[A, P]`，按以下顺序处理模式。分组不改变选择。

1. `_` 匹配整个 R，`let x` 绑定整个 R。显式指向当前 R 的记录模式（包括指向 R 的透明别名以及省略泛型实参、由期望类型推断为 R 的 `Refined { ... }`）照常检查，可以直接匹配 `value` 和 `valid`。
2. 其余数字、元组和构造模式 p 按 `R { value: p, valid: _ }` 检查。在 A 上递归检查 p，包括嵌套精化和结构内的子模式。只沿标准库精化记录的公开 `value` 字段下降。基础视图不允许的模式仍然拒绝。
3. 对展开后的模式按源码顺序做[覆盖检查](#s-refinement-coverage)。精化不继承 A 的默认匹配。观察基础值只检查 `value`，不重跑条件。

因此 [os.Path.is_absolute](stdlib/os.sp) 的 `List[Byte].Item { value: 47, rest: _ }` 只在元素位置展开为 `Byte { value: 47, valid: _ }`。换成 `value: let b` 时 b 保持 `Byte`。显式 `if 47 = b` 与 `Byte when (47 = self)` 使用相同的观察。

#### S-refinement-coverage

先按 [S-match](#s-match) 对展开后的模式做普通覆盖检查。对于每个未覆盖的情形，在该分支的上下文中用已知的构造子、字段和索引实例化 `value`。若此时 `valid` 的类型 `P(value)` 可定义归约为 `builtin.Empty`，则可将该情形补成 `R { value: p, valid: let h } => match h {}`。这里 p 表示未覆盖的基础模式，h 是新鲜绑定。已有臂的优先顺序保持不变。

例如 [非空列表](conformance/cases/static/accept/refinement-coverage.sp) 的 `Item` 臂已经覆盖所有非空情形。剩下的 `End` 使条件匹配确定失败，故可用存储的空类型证据消去该分支。所有缺口都必须分别排除。若证据类型仍然中性、归约为 `Unit` 或只是可以证明与 `Empty` 等价，此规则均不能排除该情形。不得凭条件文字推断整数范围，也不得靠运行时断言补齐覆盖。

## 动态语义

求值只对通过静态检查的基础子集项进行。求值环境绑定已求值的闭项。执行结果块时，按顺序求值局部 `let` 的初值并扩展当前环境，遇到 `e;` 则求值一次并丢弃其结果。最后求值块末尾的结果表达式，没有末尾表达式时返回 `()`。块外不能按名字引用这些局部绑定。`static` 表示容器侧声明，单凭这个关键字不要求初值在编译期求值。

### D-builtin-mltt

在项已按其类型检查后，函数应用按 β 代入，依赖对按构造分量投影，归纳消去器在公开构造子上计算到相应分支。Nat 的后继分支附带前驱的归纳结果，`List.inductor` 的 Item 分支接收首项、原尾部和尾部的归纳结果，W 的 Sup 分支附带逐个子树的归纳结果。空类型没有构造子计算式。在已知类型上，函数、元组和 Unit 分别满足相应的 η。`builtin.Id.inductor(C, base, Id.refl(a))` 定义归约为 `base`。当证据是未求值的自由变量时，`Id.inductor` 保持中性。第二阶段沿用这条规则。[逐项计算规则](stdlib/builtin.md#mltt-基础)

### D-lit

整数与字符串字面量求值为自身。标准的 `true` 和 `false` 分别求值为 `Bool.True {}` 和 `Bool.False {}`，没有第二套布尔值。`Int` 上的预设前缀 `-x` 求值一次后取相反数。中缀 `+`、`-`、`*`、`/` 按数学整数计算。

### D-list-literals

元素类型 A 确定后，列表在进入内核检查前展开为标准构造项；下式的省略号是规范元记号，不是源码展开运算符：

```text
[]             ↦ List[A].Empty {}
[e1, ..., en]  ↦ List[A].Item { value: e1, rest: [e2, ..., en] }  (n ≥ 1)
```

递归展开尾部，保持元素在结果中的次序，每个元素表达式恰出现一次。展开后使用普通构造项的检查、求值与归约规则，字面量不另设计算公理。空列表没有元素求值；`[f(x)]` 的展开只包含一次 `f(x)`，不能因语法糖额外调用它。运行层的效果约束仍由相应规则负责，字面量不授予在纯证明求值中执行宿主操作的能力。

### D-app

lambda 求值为捕获当前环境的闭包；`fn` 按其 `static` 函数绑定展开后使用相同的函数值语义。应用把实参求值后替换参数，再求值函数体。具名函数绑定的环境包含自身，以允许结构递归。

### D-interpretation

每处隐式解释执行 [S-interpretation](#s-interpretation) 已选定的函数应用。运行时先按原顺序对接收者求值一次，将结果绑定给声明处的 `self` 后求定义体，即使定义体多次引用或完全不引用 `self`。取得函数值与随后调用该函数遵守 [D-app](#d-app)。类型中的解释沿用纯项的归约规则。运行时不重新选择解释。

### D-record

记录构造只对独立 field 的实参或选定的默认值求值，不预先执行派生定义。普通类型得到带类型名的记录值；cases 内普通分支类型的构造保留其已核验的分支归属，归纳类型本体不可直接构造。字段选择读取已求值字段。

选择派生成员时，先将接收者表达式求值一次。按 [S-member-lookup](#s-member-lookup) 绑定该值，在定义处的词法环境中求 property 的定义体。选择 method 得到闭包，调用才按 D-app 执行。向上转换也只求源表达式一次，按 [S-relation-completeness](#s-relation-completeness) 取得各目标字段。允许共享纯计算，不承诺缓存、对象身份或额外的物理槽位。

### D-nat-match

本规则覆盖一般记录、归纳分支与字面量的 `match` 动态求值（保留既有规则 ID）。`match` 先求值主语一次，按源码顺序检查模式，选择第一条成功臂；只在该臂建立绑定并求值结果，后续臂不执行。Nat 加法一类程序靠对 `previous` 的结构递归减小。

### D-if

只执行 [S-if](#s-if) 展开得到的普通绑定和匹配。到达的每个条件主语和每步委托结果各求值一次，即使规则多次引用或没有引用 `self`。按顺序在首次匹配失败时转入原环境的失败分支，跳过后续条件和成功正文。具名条件在选中分支绑定其证据。额外的证明计算按 [S-condition-evidence](#s-condition-evidence) 使用纯全条件或稳定结果。只执行选中分支。归约中主语尚不足以决定所需模式时保留中性匹配，不能据此跳到兜底臂。`if` 不增加内核计算规则或运行时类型分派。

## 跨层性质

对 基础子集 程序：静态接受的闭项在求值时应得到具有该类型的值，或因规范允许的动态错误而停止。当前 基础子集 是纯全函数，没有效果。整数除以零不是“程序按规范拒绝”；实现可在运行期失败或静态拒绝，见符合性选择点 `C-div-zero`。

静态判断与动态结果必须分开记录。不能把二者合成一个 `success`。跨层性质是规范自身的要求，不是符合性案例层。
