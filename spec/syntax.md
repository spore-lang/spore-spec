# 具体语法

具体语法以 [`grammar/spore.ohm`](grammar/spore.ohm) 为准：文法名 `Spore`，默认入口 `Module = ModuleDoc? ModuleItem*`，完整消费输入。处理[块字符串](#块字符串)时先进行等宽定界和缩进检查。识别负责保留源码角色和结构；名字、可见性、类型、关联一致性和证明检查见[语义](semantics.md)。规则 ID 登记在 [rules.toml](rules.toml)。

`if C { a } else { b }` 是唯一的两路条件，省略模式时查询[类型中的匹配声明](#g-default-match)。带臂的 `match` 始终匹配原主语。`~=` 与 `~~` 分别固定表示 `builtin.Id` 与 `builtin.Path`。`==` 是普通中缀运算符。

## 词法与字面量

示例与工具的规范排版为 `x: A`：冒号前无空格、同行后一个空格；匿名元组保留逗号间隔 `(: A, : B)`。空白容忍度由文法决定，排版不改变合法性。

注释从 `#` 到行末，视同空白。行结束包括 LF、CRLF、CR、U+2028、U+2029；CRLF 是一次换行。字符串内的空白、换行和 `#` 都是内容。

硬关键字为 `type module cases case let static fn field method property axiom primitive pub when if else match import where as prefix infix infixl infixr`。`sealed`、`inductive`、`law`、`def`、`impl`、`self`、`Self`、`Type`、`max`、`true`、`false` 是普通名字，绑定与上下文角色由后续检查决定。`_` 不属于普通名字：表达式中是洞，模式中是通配符，参数位置可表示匿名参数。层级参数与泛型参数的名字不可为 `_`。

隐式 Self 不具备构造和静态成员能力，static/fn 不沿子类型关系继承，成员查找也不能更换接收者回退；这些约束见 [成员与类型项](semantics.md#成员与类型项)。识别 `Self { ... }` 或 `Child.member` 的表达式结构不表示通过这些静态检查。

### 文档注释

行首的 `##` 开始一行文档注释。标记前可用空格或制表符缩进，标记后接一个空格、制表符或行末。相邻的文档行合为一段文字，写一行单独的 `##` 可在其中分段。读取时去掉标记和紧随它的一个分隔字符，保留其余排版。文档沿用 `#` 注释的词法规则。

声明的文档紧贴在声明上一行，附着在整个声明头（包括 `pub`、`primitive` 等修饰符）上。空行或普通注释会隔开两者。文件模块的文档从文件的首个非空行开始，与后续声明或注释之间空一行。只有模块文档的文件也可在该段后直接结束。

```spore
@doc.module("Distances with explicit units.")

@doc("""
A distance in meters.

Read `meters` to get the distance from the starting point.
""")
pub type Distance {
    ## The number of meters from the starting point.
    pub field meters: Int;
}
```

### 声明属性

[可见性声明](#g-scope-declarations)和导入可以带文档属性。把 `##` 正文写在第一条属性上方，所有属性放在 `pub` 和来源修饰符之前。调用必须有圆括号，参数为一个静态文本字面量。`@doc` 和 `@doc.module` 可用[块字符串](#块字符串)。单行形式使用 `\"` 和 `\\` 表示引号和反斜线。属性名与 `@` 紧连。表达式、带前缀的字符串和其他属性名不符合文法。表达式里的维度、层级和洞仍按原来的规则解析。

| 属性 | 含义 |
| --- | --- |
| `@doc("正文")` | 与相邻的 `##` 文档块占同一个正文位置 |
| `@doc.module("正文")` | 文件模块说明。只能在文件首个模块项之前出现一次 |
| `@doc.example("引用")` | 关联一个[案例或预期绑定](stdlib/README.md#示例与反例) |
| `@since("版本")` | 记录接口首次提供的版本 |
| `@deprecated("迁移说明")` | 提示替代接口或迁移方法 |

文档提取时，空白内容、重复正文和重复属性会产生诊断。`@doc.example` 可以列出多个不同的引用。分支属性直接写在 `case` 声明上。`@doc.module` 与文件开头的独立文档块不能并用。`@doc` 始终归属声明。分组和排序见[标准库目录](stdlib/README.md#查阅目录)。

属性只提供文档信息。移除属性不改变名称解析、可见性、类型、计算或证明，也不会把普通定义变成公设或原语。

### G-literals

普通数值字面量与层级／成员选择使用的自然数分开。普通数支持十进制、小数、带符号指数、`0x`／`0o`／`0b` 进制、下划线和字母开头的后缀。层级偏移、成员序号和运算符优先级仅用无后缀的十进制自然数。

小数点两侧必须紧邻数字：`0.1`、`1.0e` 合法，`.1`、`1.` 不合法。数位之间及末尾可有下划线，进制前缀后也可有下划线。基数小数不接受。负号属于前缀运算，指数内部的正负号属于数值 token。

读取十进制主体后，只有紧接 `e/E`、可选 `+/-`、数字时才进入指数；否则整个剩余字母串是后缀，不再从后缀中搜索指数。

| 拼写 | 主体 | 指数 | 后缀 |
| --- | --- | --- | --- |
| `1e` | `1` | 无 | `e` |
| `1em` | `1` | 无 | `em` |
| `1e0` | `1` | `0` | 无 |
| `1e-3` | `1` | `-3` | 无 |
| `1e+3em` | `1` | `+3` | `em` |
| `1.0e` | `1.0` | 无 | `e` |
| `1e2e3` | `1` | `2` | `e3` |
| `1em2e3` | `1` | 无 | `em2e3` |

普通字符串是可选的非关键字字母前缀紧邻双引号，例如 `sql"text"`、`中文"内容"`。前缀不可含数字或下划线，也不能是硬关键字；`if"p" { a } else { b }` 从关键字 `if` 开始。字符串允许原始换行、任意字符转义和转义换行；词法规则不跳过内部空白或注释。CST 保留完整源码拼写，不解释前缀、后缀或转义。

### 块字符串

连续 N 个双引号（N ≥ 3）开启块字符串，后接可选的 ASCII 空格或 Tab 和一个行结束。正文从下一行开始。第一个以可选缩进和恰好 N 个双引号起始的行结束该块。右括号、分号等由外层语法读取。更多或更少的引号是正文。缺少闭合行时报错。文法的 `blockString` 规则使用[词法定界](../syntax/block-strings.mjs)后的输入。

```spore
static example = """"
    static text = """
        # raw
    """;
    """";
```

闭合引号之前的空格和 Tab 序列决定基线。每个非空白行须逐字符匹配并去掉这段前缀。空白行缩进不足时，若它是基线的前缀则输出空行。两者都不能匹配时报错。多出的空白、行尾空格、`#` 和反斜线照原样保留。分隔行本身不计入值，剩余各行以 LF 连接。相邻的分隔行得到空串。要保留末尾换行，在闭合行上方再留一行空行。移动整块时，正文和闭合行一起平移。

块字符串也可作表达式，当前不带前缀，不插值。普通字符串内的原始换行和缩进沿用原有规则。

## G-scope-declarations

每个源文件默认构成一个模块，顶层直接书写声明，无需显式模块包装。显式 `module` 声明用于嵌套容器，模块名使用小写，如 `module collections { ... }`。模块项可用 `import` 加点分路径和分号引入末段名字。[模块作用域](semantics.md#s-container-scope)

声明按直接所在的作用域识别。模块使用 `ModuleItem`，类型和分支使用 `TypeItem`，结果块使用 `BlockItem`。`let` 只出现在函数体等可执行结果块中，文件顶层、嵌套模块体和类型体均不能直接声明 `let`。`field`、`property`、`method` 只出现在类型或分支中，模块和结果块不能直接声明它们。文法在模块、类型和结果块中均识别带来源修饰符的签名。`primitive` 声明的标准库模块归属由静态检查判定。[S-primitive](semantics.md#s-primitive)

函数声明头使用单个名字。类型的容器侧函数在 `type` 或 `case` 正文中写作 `fn f`，调用时使用 `T.f(args)`。所有来源修饰符遵循同一文法。[关联函数](semantics.md#s-associated-function)

嵌套声明重新确定作用域：函数里的嵌套模块也不能直接写 `let`；类型成员的函数体、property 定义体、字段默认值或 static 初值中的结果块则可写 `let`。非空结果块可用表达式给出结果，也可以仅含声明或语句。

| 表面形式 | 角色 |
| --- | --- |
| `import builtin;` / `pub import builtin.Path;` | 导入模块或可见的声明。加 `pub` 时以同一身份再导出 |
| `module m { ... }` / `module m;` | 没有类型能力的嵌套容器，分号表示空体 |
| `type T { ... }` / `type T;` | 新类型的容器侧绑定，分号表示空体 |
| `type T { cases { ... } }` | 显式分支集合，无本体记录构造器 |
| `cases { case A; case B { cases { case C; } } }` | 透明分支分组，可嵌套分支 |
| `let x: T = e;` / `let x = e;` | 结果块中的局部词法绑定 |
| `let x: T;` | 结果块中待补定义的词法声明 |
| `let (let x, _) = pair;` | 结果块中必须带初值的模式绑定 |
| `static x: T = e;` | 容器侧绑定 |
| `fn f(x: A) -> B;` | 待补定义的 `static` 函数绑定 |
| `fn f(x: A) -> B { b }` | 用块体定义函数 |
| `overload sum { Int.add; Nat.plus; }` | 声明[具名重载集](#g-overload) |
| `field x: T;` / `field x: T = e;` | 实例字段要求 / 可改写的默认值 |
| `erased field h: P;` / `pub erased field h: P = e;` | 运行时擦除的实例字段，标记写在可见性之后、`field` 之前 |
| `field f: A -> B;` | 实例函数字段，取值时不额外绑定 self |
| `property x: T = e;` | 直接引用实例成员的固定派生定义 |
| `method f(x: A) -> B { b }` | 函数值 property 的简写，必须有块体 |
| `field p: [X] -> P;` | 实例必须提供的证明成员 |
| `axiom static p: [X] -> P;` / `axiom fn p[X](x: A) -> P;` | 显式公设值或函数 |
| `primitive type T { ... }` / `primitive static t: T;` / `primitive fn f(x: A) -> B;` | 标准库 `builtin` 模块中绑定到理论原语的签名 |

`fn` 和 `method` 的定义只接受结果块。签名参数在块体内绑定，例如 `fn increment(n: Int) -> Int { n + 1 }`。文法拒绝定义位置的 `= Expr;`，即使给出的是 lambda 或块。要直接绑定函数值，可以写 `static two: () -> Int = other_two;` 或 `property run: A -> B = transform;`。见[函数绑定规则](semantics.md#s-container-scope)。

块体前可省略结果注解。显式结果注解用 `HeaderExpr`，避免把 `{` 读成构造体。`fn f(x: A) -> B;` 是待补定义的声明，`method` 不接受这种声明。结果块允许以分号结尾的表达式语句 `expr;`，末尾可为结果表达式或至少一条语句，空块 `{}` 仍拒绝。

`property` 是硬关键字。`property ValueBinder: Expr = Expr;` 中类型、等号、定义体和末尾分号都必需。隐式参数写在冒号右侧的函数类型中，如 `property map: [B] -> (A -> B) -> Option[B] = f => box.map(f);`。文法拒绝 `property map[B]: ...`。层级参数仍紧跟关键字，如 `property@<u> id: [A: Type@<u>] -> A -> A = a => a;`。

定义体可用结果块，如 `property area: Int = { let w = width; w * height };`。`:=` 仍是自定义运算符。`field x: T = e;` 提供构造默认值，`property x: T = e;` 给出固定定义。两者在 CST 和结构解释中保留不同的声明种类。[成员特化](semantics.md#s-member-specialization)

`method` 的隐式参数组写在名字后。例如 `method map[B](f: A -> B) -> Option[B] { Option.monad.map(f)(self) }`。方法有隐式接收者。[成员选择](semantics.md#s-member-lookup)

实例 field 可以有默认值；证明要求使用普通 field。`field p: [X] -> P;` 与 `field p: [X] -> () -> P;` 保留证据值族／零参证据函数的区别。`let x;`、没有初值的模式绑定、`static` 模式绑定均拒绝；旧 `def fn`、`let fn`、`static let` 写法不再使用。

`type`、`case`、`module` 共享参数化的 `ContainerBody<item> = ScopeBody<item> | ";"`，类型与分支传入 `TypeItem`，模块传入 `ModuleItem`。末尾分号等价于空 `{}`，完整保留参数、归属子句、关系子句及分支索引；不产生待补类型体的义务。

`type` 和 `case` 共用定义头。名字及参数之后可以写一条简写判断，再写一个可选的 `where` 列表。`type A: Type@<u>` 约束宇宙，`type A <: C` 表示子类型。多条判断写作 `type A where A: Type, A <: C, A <: D { ... }`。分支也可以写 `case K where K: Type, K <: Base;`。详见 [G-relations](#g-relations)。

每个类型正文至多一个 `cases { ... }`；内部只接受 `case` 分支声明，不接受 type、let/static 别名、field、property、method、fn 或 module。每个 case 的正文按类型成员规则检查，可以再含一个 cases。普通类型没有 cases 时是记录；显式 `cases {}` 是无值类型，不能与省略 cases 合并。cases 必须写花括号，不能写 `cases;`。

cases 在 CST 中保留，但不引入名字或词法作用域；`case` 不接受 `pub` 修饰符，直接继承所属类型的可见性。所属、重复块及重复名字由静态规则检查，见 [S-inductive](semantics.md#s-inductive)。索引分支保留 `case Nil <: Vec[A, zero];` 的定义头子句，用于既有的所属索引约束；完整索引展开仍见待定设计。

旧 `inductive type`、cases 内的 `type`、独立 `law` 及 `case C = Existing` 声明不再使用。`inductive`、`law` 和 `sealed` 现在可以作普通名字；case 是关键字。

`type T = expression;` 已移除。类型值与其他值使用同一绑定语法：局部名字写 `let T = expression;`，容器侧名字写 `static T = expression;`。

`type`、`module`、`static`、`fn` 和 `overload` 建立容器侧绑定，可递归嵌套。所有可标注可见性的声明默认私有，公开使用 `pub` 或 `pub(package.internal)`；`let` 只建立词法绑定，不接受 `pub`，不参与外部成员查找。可见性、定义完整性和继承默认值的合法性是静态义务。

直接实例字段声明统一使用 `field ValueBinder: Expr`，注解必需；类型和分支中都采用这一形式。裸 `name: T;` 不引入字段或新名字，而是对已有项的归属检查。函数参数、泛型参数、模式字段和构造体里的 `name: value` 不加 `field`；`data` 仍是普通名字。

## G-membership

独立归属判断写作 `F: C;`。左侧引用既有项，右侧使用 HeaderExpr，末尾分号必需。可在前面绑定层级和项参数，例如 `@<u>[A: Type@<u>] F[A].view: C[A];`。参数只在该判断内有效。文法拒绝 `F: C { ... };`，包括空正文。

具名结构值写作 `static view: C = C { ... };`。独立判断 `F.view: C;` 的核验见 [S-membership-assertion](semantics.md#s-membership-assertion)。

## G-axiom

`axiom` 和 `primitive` 是互斥的来源修饰符。可见性写在最前面，如 `pub axiom fn f(x: A) -> B;`。公设可以修饰 `fn` 或 `static`。原语还可修饰普通的 `type` 声明，见 [G-primitive](#g-primitive)。`fn` 要求带约束的参数和显式返回类型，`static` 要求显式类型。两者均以分号结束，只能有签名。类型注解接受完整 Expr，包括用于计算类型的结果块。层级参数在 `fn`／`static` 后、名字前；`fn` 的隐式参数在名字后，`static` 使用 `ValueBinder`（不在名字后附带 `[...]`，改用隐式函数类型 `[A: Type] -> B`）。

`axiom static p: P;` 提供 P 的项，`axiom fn p() -> P;` 提供零参函数。语法树保留签名种类和来源修饰符。带证明体的独立定理写成 `fn p(x: A) -> P { proof }` 或 `static p: P = proof;`。

原语或公设的函数签名也在所属容器中使用单个声明名。

## G-primitive

`primitive fn` 与 `primitive static` 沿用 [G-axiom](#g-axiom) 的可见性和签名形式。

`pub primitive type@<k> Id[T: Type@<k>, x: T, y: T] { ... }` 使用与 `type` 相同的声明头、正文和可见性。解析树保留 `TypeDecl` 及其 `primitive` 标记。体内的函数签名以分号结束，普通函数定义使用结果块。静态检查按声明归属及类型核对[原语规则](semantics.md#s-primitive)，登记的操作见 [同一类型](stdlib/builtin.md#同一类型与相等)与[立方路径](stdlib/builtin.md#立方路径与-kan-契约)。

## G-parameter-constraints

`TypeBinder = LevelParams? ident TypeGenericParams?` 专用于 `type` 与 `case` 声明头，允许在隐式参数名前可选写出变型标记 `+`（协变）或 `-`（逆变），如 `type@<u> Box[+A: Type@<u>]`、`type Sink[-A]`；省略标记表示不变，具体检查规则见 [S-variance](semantics.md#s-variance)。变型符号采用 `Variance = ("+" | "-") ~opChar`，避免与多字符自定义符号或列表字面量 `[+x]` 冲突。

`fn` 与 `method` 使用 `NameBinder = LevelParams? ident GenericParams?`，不接受 `+`／`-` 变型标记。`field`、`字段初始化`、`property`、`static`、`let` 及带来源修饰符的 `static` 统一使用 `ValueBinder = LevelParams? ident`，名字后不能附带 `[...]`，隐式参数写在冒号右侧的函数类型中。文法中的 `TypeGenericParams` 与 `GenericParams` 均为非空 `[...]`。在 `fn f[A: Type, n: Nat](x: Vec[A, n])` 中，A 和 n 是隐式参数，x 是显式参数。类型与值都可以放在显式或隐式参数组中。确定没有推断来源时在[声明处警告](semantics.md#s-implicit-parameter)，调用者可以按位置补传。

隐式参数也可直接出现在一等隐式函数类型 `[A: Type] -> B`、`[A] -> B`、`[T <: Base] -> B` 和隐式 lambda `[A: Type] => e`、`[A] => e` 中。非空约束列表与 `GenericParams` 一致；空的 `[] -> B` 与 `[] => e` 均语法拒绝（空 `[]` 仅作列表字面量）。当整个方括号组直接位于 `->` 或作用箭头之前时，该组只按隐式参数解析。即使缺少合法绑定项也不回退为列表参数域，故 `[1] -> R` 和 `[A, 1] -[IO]-> R` 都拒绝。换行或注释不改变这个判断。若组只是复合参数域中的一部分，如 `[] ~= xs -> R` 或 `F[1] -> R`，仍按通常表达式规则解析。省略约束表示由上下文推断，不默认补成 `Type`。在 checking 模式下，期望类型为 `[A] -> B` 时允许直接写主体而不显式重复 `[A] =>`，例如 `static id: [A] -> (a: A) -> A = a => a;`。

在可调用的参数组中，`erased` 写在绑定名前，如 `fn keep[erased A: Type](x: A, erased h: Int) -> A { x }`、`(erased _: Int) -> Int` 或 `(erased h) => 42`。单个标记参数的 lambda 也要写括号。在实例字段中，`erased` 写在可见性之后、`field` 之前，如 `pub erased field valid: P(value);`。`erased` 是上下文关键字，`(erased: Int)` 与 `field erased: Int;` 仍声明名为 erased 的普通参数或字段。调用和构造处照常提供实参，不写标记。`property`、`method`、`fn`、`static` 与名义类型参数不接受该前缀。共用参数组和字段语法的各位置按 [S-erased-parameter](semantics.md#s-erased-parameter) 检查。

隐式参数、普通参数、箭头参数和 lambda 参数都可带约束。`x: A` 是项参数，`B <: A` 是有上界的类型参数。普通函数参数必须有约束，隐式参数和 lambda 参数可省略约束。

`fn f[B <: A](C <: B, _: (B <: A), x: B) -> B { x }` 中，`B`、`C` 是新绑定，匿名参数则提供已有关系命题的证据。参数约束不登记全局实现关系。

参数也可以拥有自己的隐式参数组，例如 `f[X]: (x: X) -> X`，写全约束为 `f[X: Type]: (x: X) -> X`。X 绑定在 f 自己的 telescope 与类型中，同级参数及外层函数体看不到 X。调用 `f[Int](n)` 按位置补传 X，调用 `f(n)` 则由 [S-generic-inference](semantics.md#s-generic-inference) 检查能否推断。

## G-relations

`where` 是硬关键字。`where` 后至少写一条完整判断，条目之间用逗号分隔，末尾允许一个逗号。每条判断显式写出主语、一个 `:` 或 `<:` 和一个目标。换行与注释只充当空白。`type A: Type@<1> where A <: C {}` 也可以把宇宙归属移入列表，写成 `type A where A: Type@<1>, A <: C {}`。

主语是名字引用，可带层级实参与一组隐式实参。`where` 引用已有绑定，主语的归属和作用域见 [S-where](semantics.md#s-where)。下例中 `T` 是参数，`Box[T]` 是当前定义的类型项。

```spore
type@<u> Box[T]: Type@<u>
where
    T: Type@<u>,
    T <: Comparable,
    Box[T] <: Container[T],
{
    pub static label: Named = Named { name: "Box" };
    pub field value: T;
}
```

简写和列表条目的目标都使用 `HeaderTargetExpr`。顶层的 `<:` 只能引入一次判断，关系命题作为目标时需加括号，如 `type F[p] where p: (B <: C);`。文法能识别 `type A: B;`，当 B 是普通结构类型时，[宇宙约束](semantics.md#s-type-item-membership)会静态拒绝。文法拒绝 `type A: B <: C;`、`type A: B, C;` 和 `type A where A: B, <: C;`。结果块 `{ A <: B }` 中仍可直接写关系表达式。原始 CST 保留每条判断的主语和目标。

`impl` 是普通名字。`impl A <: B;` 不再是声明。`<:` 在参数约束和关系命题中只要求已有关系。`:>` 是保留符号，文法在所有位置拒绝它，包括运算符登记。定义头关系受 [S-relation-completeness](semantics.md#s-relation-completeness)、[S-path-coherence](semantics.md#s-path-coherence) 与 [S-variance](semantics.md#s-variance) 约束。

```spore
type Display {
    field render: () -> Str;
}

type Label <: Display {
    field text: Str;
    method render() -> Str { self.text }
}

type Ready <: Display {
    field render: () -> Str = () => "ready";
    method label() -> Str { "ready" }
}
```

## 结构解释

原始 Ohm CST 不执行 fixity 消解。`syntax/cst.mjs --shape` 是结构比较工具：去掉分组和纯转发层，展开文法中的分隔列表辅助规则，将容器的分号空体与 `{}` 归为相同结构；保留 cases 块（包括空块）、元组、列表字面量、参数元数、约束角色与结构尾随，再按作用域登记结合运算符。原始 CST 仍保留空体的两种拼写，不规定公开 AST 协议。

### G-expression-contexts

类型注解、绑定初值、泛型实参与项共享 `Expr`。`static X = n + 1;` 是普通容器侧绑定，名字大写不表示其结果是类型。`F[n + 1]`、`F["x"]`、`F[R { x: 1 }.x]` 可以直接组合。

声明体前的 `HeaderExpr` 与定义头判断的 `HeaderTargetExpr` 在外层都不消费裸记录、块或控制表达式。后者另有限制，见 [G-relations](#g-relations)。括号、调用和泛型实参内部恢复完整 `Expr`，例如 `fn f() -> (if p { A } else { B }) { x }`。层级仍使用封闭文法。

### G-refinement-condition

前缀 `when (C1, …, Cn)` 是表示条件成功证据类型的原子表达式。括号必需，至少一项，可带尾逗号。每一项是显式模式条件 `P = e` 或完整表达式 e。`when (a, b)` 顺序测试两项，`when ((a, b))` 以一个元组为主语。`when (C) -> Empty` 以该证据类型为函数的参数类型。前缀形式沿用当前位置的词法作用域。

后缀 `A when C` 在条件内引入 `self: A`，形成精化。后缀 `when` 比中缀运算符结合得松，比箭头结合得紧。`A when p -> B when q` 读作 `(A when p) -> (B when q)`，`x => A when p` 读作 `x => (A when p)`。精化整个函数类型写 `(A -> B) when q`。C 复用[两路条件](#g-if-match-subject)的语法。括号外的逗号属于外围列表。

- 省略模式写 `A when e`。e 可含完整的中缀链。用箭头表达式作条件时加括号，声明头中的复杂主语也须分组。`when` 不能无括号连续串接：`Int when self >= 0 when self < 256` 语法拒绝，嵌套精化写作 `(A when C1) when C2`。
- 显式指定模式写 `A when (P = e)`。这对括号必需，里面的 e 使用完整的 Expr。模式中的 `let` 可在后续条件中使用。
- 一组条件写 `A when (C1, C2)`，可带尾逗号，也接受单项 `A when (C1,)`。这种写法形成一层精化。把元组值作为单个裸条件可写 `A when ((a, b))`。`A when (a, b).0` 的主语仍是字段选择。

在 `static x: Int when (47 = self) = 47;` 中，括号内的 `=` 分隔模式与主语，括号外的 `=` 引入初值。即使裸条件也能读作模式，`static x: Int when Flag.On {} = 47;` 的初值仍是 `47`。`=>` 连接匹配臂的模式与结果，或 lambda 的参数与函数体。`when (_ => true)` 将整个 lambda 读作裸条件，是否有默认匹配由静态检查决定。

### G-tuples

`(x)` 是分组，`()`、`(x,)`、`(x, y)` 是不同元数的元组表达式。元组和参数列表允许尾逗号；`(,)`、`(x,,)` 拒绝。不能仅凭出现在注解中或多套一层括号，就把元组表达式断言为元组类型；零元组类型写作 `(:)`，单元素类型写作 `(: A,)`，多元素类型写作 `(: A, : B)`；冒号标出字段类型，单元素保留尾逗号。依赖字段可以命名，如 `(A: Type, value: A)`。`(:)` 表示标准库类型 `builtin.Unit`，`()` 是它的零元组项。

紧邻箭头的括号按参数列表解释：`() -> R` 零参，`(A, B) -> R` 两参，`(pair: (: A, : B)) -> R` 单个元组参数。`((A, B)) -> R` 在 CST 中仍保留一个参数及其内部元组表达式，是否为合法域由静态检查判断。`f()`、`f(())`、`f((a,b))` 不自动拆包或打包。`(:)`／`builtin.Unit` 与用户另行声明的同名 nominal 记录保持身份区别。

### G-list-literals

表达式位置的 `[]`、`[e]`、`[e1, e2]` 构造列表，元素使用完整 `Expr`，允许尾逗号、换行和注释。`[,]`、`[e,,]`、缺少分隔逗号和未闭合的方括号均拒绝。这里不包含重复、区间、展开或推导式语法。

```spore
static empty: List[Str] = [];
static words = ["run", "my repo",];
static nested = [[], ["run"]];
```

列表字面量是独立的原子表达式。跟在表达式后的非空 `[arg, ...]` 仍按 G-postfix 解析为泛型实参：`List[Str]` 是类型应用，`f([a, b])` 传入一个列表，`F[[a, b]]` 的一个泛型实参是列表，`F[a, b]` 则有两个泛型实参。`f[]` 仍拒绝；`xs[0]` 不因此获得索引含义。

原始 CST 和结构比较都保留 `ListLiteral` 节点及元素顺序、数量和嵌套；`[x]` 不折叠为 `x`，`[]` 不等同于 `()`。分组和尾逗号不改变结构。结构比较不执行列表的类型推断或构造器展开。

构造目标、元素类型推断和展开见 [S-list-literals](semantics.md#s-list-literals) 与 [D-list-literals](semantics.md#d-list-literals)。本规则只增加表达式写法；列表模式仍须另行规定。

### G-holes

`_` 是由上下文求解的推断占位；`@{}` 是显式未完成项，可以出现在普通表达式位置，包括类型、参数和被调用者：

```spore
fn choose(repository: Repository) -> Result[FilePath] {
    @{}(repository)
}
static pending: @{} = @{};
```

当前只接受连续的 `@{}` 词法单元。花括号内部的语法留待后续设计；`@{name}`、`@{expression}`、`@{ }` 和 `@ {}` 均不在当前语法内。每次出现都是独立 hole，不参与名字解析或跨位置共享一个解。CST 保留 `explicitHole` 节点，不将它降为普通块、标识符或 `_`。

旧 `?` 与 `?name` 不再是 Hole。单独的 `?` 继续保留，`??`、`?+` 等完整符号仍可作为自定义运算符。模式 `_` 仍是通配符；本规则不把 `@{}` 加入模式、维度或层级语法。未完成项的静态边界见 [S-holes](semantics.md#s-holes)。

### G-operator-tokens

普通符号字符为 `+ - * / % = < > ! : & | ^ ? $`，连续字符最长匹配。精确保留 `->`、`=>`、`=`、`:`、`<:`、`:>`、`?`；扩展 `->>`、`==>`、`::`、`:=`、`<:>`、`:>>` 以及 `==` 均为普通自定义符号。`~` 不在字符集中，只出现在专用记号 `~=` 和 `~~` 中。单独的 `~`、`~==` 和 `~~=` 都拒绝。

`a+-b` 是 `a`、`+-`、`b`；`a + -b` 是中缀 `+` 和前缀 `-`。`a=-1` 中的 `=-` 不是定义等号与负号，定义应写 `static a = -1;`。空白分隔 token，不决定同一 token 的角色。层级结束符 `>` 单独作为分隔符：`F@<u>>x` 仍等同于 `F@<u> > x`。

### G-overload

`overload name { e1; e2; }` 在模块、类型、分支或表达式块中声明具名重载集。名字是单个标识符，不带层级、参数、类型注解或限定路径。允许通常的可见性修饰。花括号内至少有一个候选表达式，每项以分号结束。右花括号结束声明。

```spore
pub overload sum { Int.add; Nat.plus; }
infixl:60 "+" = sum;
static n = sum(1, 2);
```

[调用](#g-postfix)沿用普通后缀语法，`(sum)(1, 2)` 与 `sum(1, 2)` 等价。候选表达式可写 `keep[Int]`。集合名的使用位置由 [S-overload](semantics.md#s-overload) 检查。`overload` 只在声明头和匿名候选集开头是上下文关键字，`static overload = 1;` 仍合法。

### G-precedence

期待操作数时符号是前缀，读到操作数后是中缀；没有符号后缀。`a ++ ++ b` 是中缀 `++` 后接前缀 `++`，两种角色分别登记。原始 `OperatorChain`、`PrefixOperand` 仅保存角色，不预设所有前缀都比中缀强。

```spore
prefix:70 "-" = negate;
infixr:80 "**" = power;
infixl:60 "+" = overload { Int.add; Nat.plus; };
infix:50 "==" = eq.test;
static value = -a ** b; # 即 -(a ** b)
```

登记由结合方式、冒号、十进制自然数优先级、带引号的符号、`=`、目标和分号组成。`prefix` 指定前缀。中缀的 `infixl`、`infixr`、`infix` 分别指定左结合、右结合、非结合。优先级越大结合越紧。前缀先于同级中缀结合。

目标可以是一个表达式，如 `infixl:60 "<+>" = (x: Int, y: Int) => f(x, y);`。`=>` 在这里引入 lambda 体，不能代替登记的 `=`。也可以引用[具名重载集](#g-overload)，或在等号后紧接 `overload { f; g; }` 写出匿名集合。匿名形式只用于运算符目标，沿用相同的非空候选列表，登记仍以分号结束。

模块、类型、分支和表达式块各有词法作用域。相同拼写可以各登记一次前缀和中缀。相同角色的第二次登记一律冲突。内层可以整条遮蔽继承的登记，退出作用域即恢复。登记覆盖整个当前作用域，包括声明前的用例，不进入兄弟或外层作用域。先按这张表确定分组，再按 [S-operator](semantics.md#s-operator) 检查目标和操作数。

普通预设登记来自 [builtin.sp](stdlib/builtin.sp)。其他符号必须显式登记。`~=` 和 `~~` 分别固定指向 `builtin.Id` 和 `builtin.Path`，不受[作用域中的同名绑定](semantics.md#s-container-scope)影响。两者与 `<:` 均不可重定义。

| 运算符 | 优先级 | 结合性 |
| --- | ---: | --- |
| `-`（前缀） | 70 | `-a * b` 读作 `(-a) * b` |
| `* / %` | 70 | 左结合 |
| `+ -` | 60 | 左结合 |
| `== != < > <= >=` | 50 | 非结合 |
| `<:` | 40 | 非结合，固定 |
| `~=`、`~~` | 30 | 非结合，固定 |

预设的 `a < b < c`、`a < b == c` 均无法分组。判断两个相邻区间条件可写 `if (a < b, b < c) { true } else { false }`。写成 `(a < b) < c` 只确定分组，随后仍须检查左操作数的布尔类型。

同级非结合链与左右结合冲突需要显式括号；弱前缀不能绕过这个要求。优先级只作用于单个运算符链，不跨越括号、箭头或结构尾随边界。未知符号、登记冲突和结合冲突可以通过 Ohm 识别，但结构消解须失败。

### G-postfix

`()` 显式调用、非空 `[arg, ...]` 按位置补传隐式实参、`@` 维度应用、`.name`／`.0` 成员选择以及 `{ name: value }` 构造体是固定的结构尾随，从左到右结合。即使 i 是整数，`xs[i]` 也只补传隐式实参。按下标取值可以调用容器提供的普通方法，如 `xs.get(i)`。这些尾随的解释由文法给定，不能用运算符声明重定义。隐式实参可以应用到计算结果，例如 `p@i[A](x)`。独立的 `[...]` 按 G-list-literals 构造列表。层级组 `@<...>` 只属于名字引用或具名成员，不能直接应用到计算结果。`@[...]` 只属于维度类型，见下文。

`ValueBinder` 也用于字段初始化；没有声明关键字时，层级组直接置于名字前，可写 `T { @<u> f: [A: Type@<u>] => x => x }`。上述归属不要求字符紧贴，组之间允许空白、注释和换行。

### G-lambda-arrow

`->` 低于全部中缀并右结合；`A -> B ~= C` 是 `A -> (B ~= C)`，`A ~= B -> C` 是 `(A ~= B) -> C`。`~~` 遵循同一规则。结构消解要求为 `a ~= b ~~ c` 等同优先级混合链显式加括号。一等隐式函数类型 `[A: Type] -> B`／`[A] -> B` 与显式函数类型共享同一箭头优先级与右结合性。lambda 体继续向右延伸。显式 lambda 参数支持名字、匿名参数和约束；隐式 lambda 使用 `[A: Type] => e`／`[A] => e`。完整模式参数仍未提供。

### G-effects

普通函数类型、显式或隐式参数组、`fn` 与 `method` 的结果注解可把 `->` 换成 `-[E, F]->`。两种箭头优先级相同且右结合。`A -[E]-> B -> C` 的作用标在第一次调用，`A -> B -[E]-> C` 标在第二次。维度绑定仍只写 `@i -> A`。参数值与隐式参数的应用写法不变。

`-[` 和 `]->` 各自连续。中间是可空、可带尾逗号的限定名字列表。每项在接口名后依次允许一组层级实参和一组形成实参，如 `io.State@<0>[Int]`。两组均可省略，写出时非空。完整箭头优先于减号和列表，`x-[a]` 仍可表示减法。CST 和结构比较保留标签、参数、顺序及所属箭头，集合相等另按 [S-effects](semantics.md#s-effects) 判断。

`effect Ask[A: Type] { fn get() -> A; }` 在容器中声明一个或多个操作。每个操作只写签名，外层箭头固定为 `->`，应答本身可以是函数。请求直接写作 `Ask[Int].get()`。它与普通成员调用共用语法，按[名称解析](semantics.md#s-effects)区分。

`handle read() { Ask[Int].get() => k => k(42), let x => x }` 与 `match` 共用主语的表达式限制，也可以写 `handle { read() + 1 } { Ask[Int].get() => _ => 0 }`。花括号内至少有一臂，臂之间用逗号分隔，可以带尾逗号。

- 正常结果臂复用 `match` 的 `pattern => e`，可以有多臂，也可全部省略。
- 操作臂写作 `E.op(patterns) => k => e`。操作路径必须限定到接口，参数使用普通模式。两个 `=>` 之间必须写单个名字或 `_`。名字绑定本臂的续延，`_` 放弃续延。应答只能通过调用续延送回，见 [D-handler](semantics.md#d-handler)。

接口与操作各自使用 `NameBinder`。例如 `effect@<u> Ask[A: Type@<u>] { fn get() -> A; }`。请求 `io.Ask@<0>[Int].get()` 和处理臂 `io.Ask@<0>[Int].get() => k => k(42)` 均在最后一个点之前实例化接口。操作名之后还可写独立的 `@<...>` 与 `[...]`，例如 `Echo.echo[Int](42)`。处理臂的操作组绑定多态参数，见 [S-handler](semantics.md#s-handler)。静态集合参数写 `[E: EffectSet@<e>]` 或 `[E: EffectSet]`，与普通项共用参数组语法，按[作用宇宙](semantics.md#s-effect-universe)检查。

有定义体的 `fn` 或 `method` 可在参数和可选结果注解后写 `decreases m`。m 使用声明头表达式，多个度量写作 `(m, n)`。签名声明不能附带度量。`effect`、`handle`、`decreases` 均为上下文关键字。

### G-defer

可执行[结果块](#g-scope-declarations)中可以写 `defer e;`。e 使用完整表达式，分号必需。例如 `defer Lock.release();` 或 `defer { close(file); unlock() };`。这是一条语句，不能充当初值、块末尾的结果表达式或容器成员。只有这条语句的块正常返回 `()`。

`defer` 是上下文关键字。若整句可以解析为普通表达式语句，优先按普通语句识别。例如 `defer(x);` 和 `defer (x);` 都立即调用名为 defer 的函数。需要延迟带括号的表达式时可用显式块，如 `defer { (f)(x) };`。CST 与结构比较保留 `DeferStmt`，使[延迟语句](conformance/cases/syntax/structure/defer-delayed.sp)区别于[立即调用](conformance/cases/syntax/structure/defer-immediate.sp)。检查与退出顺序见 [S-defer](semantics.md#s-defer) 和 [D-defer](semantics.md#d-defer)。

### G-interpretation

在 `type` 或 `case` 的直接正文中，用 `as type = e;` 或 `as fn = e;` 声明一条[解释](semantics.md#s-interpretation)。这两种解释在 `as` 后使用小写硬关键字 `type` 或 `fn`，再跟可选的 `: T`、必写的 `= e` 和分号。声明随所属类型可见，不接受 `pub`、来源修饰符或独立参数组。模块、结果块和 `cases` 列表均不接受该声明。

```spore
type Step {
    pub field carrier: Type@<0>;
    pub field next: carrier -> carrier;
    as type = carrier;
    as fn = next;
}
type Increment {
    as type: Type@<0> = Int;
    as fn: Int -> Int = x => x + 1;
}
```

T 与 e 都使用完整的 `Expr`。`as fn: (A -> B) = f;` 与 `as fn: A -> B = f;` 的结构相同。CST 的 `AsDecl` 保留位置关键字、可选的 `ValueSignature` 和 `Initializer`。`as Type@<0> = self.carrier;` 与 `as (A -> B) = self.f;` 在语法阶段拒绝。

表达式没有 `e as T` 或 `e as _` 形式。类型注解 `x: s` 和调用 `s(x)` 保留普通的源码结构。位置唯一性、结果类型和使用处的展开由 [S-interpretation](semantics.md#s-interpretation) 检查。例如 `as type: Int = 42;` 能通过文法识别，静态检查会拒绝该注解。

### G-record-rules

记录类型或叶分支的直接正文中可以声明 `as super = raw;`、`as super: Int = raw;` 和 `from raw;`。文法中 `super` 和 `from` 是上下文关键字，其他位置仍可以作为名字。两条规则都不引入名字，不接受可见性修饰符、独立参数组和外部登记。

`AsDecl` 保留 `superKw`、可选的类型注解和初值，初值按一般表达式识别，再由 [S-record-projection](semantics.md#s-record-projection) 限制为单个字段名。`FromFieldDecl` 在 `from` 后只接受一个标识符和分号。两者的[结构不同](conformance/cases/syntax/structure/record-field-rules.toml)。

### G-default-match

`type` 和 `case` 的直接正文只用 `match P;` 声明默认模式，例如 `match Bool.True {};` 或 `match Status { code: 0 };`。P 沿用 [Pattern](#g-patterns)。分号必写，不能另给主语，不能加可见性修饰符。声明与 `field`、`property`、`method` 并列，不能写在文件顶层、模块、可执行块或 `cases` 分支列表中。

[带表达式的声明](conformance/cases/syntax/reject/default-match-projection.sp)和[只有表达式的声明](conformance/cases/syntax/reject/default-match-delegation.sp)均不通过文法。条件中的 `if P = e` 和 `when (P = e)` 保持显式主语。[S-default-match](semantics.md#s-default-match) 检查静态构造头、禁止绑定和归纳家族内的唯一性。

### G-if-match-subject

控制主语的外层不含裸记录、块、控制表达式、lambda 和函数类型，复杂主语用括号进入完整表达式。支持 `else if` 链，最后一个 `else` 必须存在，没有 `elif` 别名。结果块须非空。末尾表达式给出结果，只有声明或语句时返回 `()`。例如 `{ f() }` 取调用结果，`{ f(); }` 丢弃它。

`if C { a } else { b }` 是唯一的两路条件。条件列表 C 用逗号分隔，每项是显式模式条件 `P = e` 或省略模式的 `e`，不加 case。右侧 e 使用控制主语的表达式边界，模式 P 使用下述 Pattern。CST 保留关键字、条件顺序和两类条件的区别。结构比较保留显式模式与省略模式的区别。`match` 不能引导这种条件，`match C { a } else { b }` 语法拒绝。

```spore
fn value_or(input: Option[Int], fallback: Int) -> Int {
    if Option.Some { value: let x } = input, x > 0 { x } else { fallback }
}
```

具名形式 `if h: C` 或 `if h: C1, C2` 将本次测试的证据绑定在两个分支中，也支持括号分组 `if h: (C1, C2)`。冒号左侧是一个名字。`A when (C1,)` 允许单项带尾逗号的条件列表。

绑定的成功作用域和短路见 [S-if](semantics.md#s-if)／[D-if](semantics.md#d-if)。带臂的 `match e { P => result, ... }` 没有尾随 `else`，也不补默认模式。guard、assert 和循环的退出及运行边界尚未确定。

### G-patterns

模式支持记录、元组、分组、非负整数字面量、通配符和显式名字绑定 `let x`。负数与字符串字面量模式暂不在当前文法内。构造头引用已有定义，命名的零字段构造器必须写 `Flag.On {}`；`_` 不绑定。记录字段写 `value: let x`，不能用旧 `{ x }` 简写或 `value: x` 隐式绑定。

```spore
fn first(pair: (: Int, : Int)) -> Int {
    match pair { (let x, _) => x }
}
```

记录模式的 `...` 忽略其余字段，`(R) { ..., }`、`R { x: let x, ..., }` 均可识别。裸 `true`、`false` 和其他名字不是绑定模式。模式中的已有值比较、替代模式、guard 以及普通 let 解构的完整静态约束仍见待定设计。

### G-level

层级包括名字、洞 `_`、十进制自然数、`+` 自然数偏移、合层 `\/` 和分组。声明与引用都允许普通名字 `max`，合层不再使用单词 `max`。`+` 高于 `\/`；`@<u + 1 \/ v>` 与 `@<(u + 1) \/ v>` 同构。层级不是运行时数值，不接受后缀、科学记数法、函数调用或变量偏移。层级和泛型列表均非空，允许尾逗号。

声明头把层级参数写在关键字后、名字前：`fn@<u> keep[A: Type@<u>]`、`type@<u, v> T`、`static@<u> Reflexivity`、`type@<u> Box[T: Type@<u>] <: Container[T]`。`fn`、`effect`、`type`、`case`、`field`、`property`、`method`、`static` 和 `let` 共用这个顺序，带来源修饰符时仍写 `axiom fn@<u> f` 或 `primitive static@<u> T`。独立归属判断的层级组位于泛型参数前。尖括号里只能是层级名字，不能绑定数字、洞或层级表达式。拒绝旧声明 `fn f<u>`、`fn f@<u>`。表达式、注解和模式里的层级实参仍写 `@<...>`，因此 `Foo<u>` 不是层级应用，`Type@<u>` 才是。省略 `@<...>` 表示待推断的层级，不表示省略了维度。`>` 仍单独结束层级实参：`F@<u>>x` 等同于 `F@<u> > x`。

### G-dimension

`@i => e`、`@(i, j) => e` 抽象维度；`@i -> A`、`@(i, j) -> A` 是维度类型。单原子应用写 `p@i`、`p@0`、`p@1`；多个维度写 `p@(i, j)`。维度表达式只有名字、端点 0／1 和括号。`p@2`、`p@_`、`p@~i`、`p@(~i)`、`p@(i & j)`、`p@(i | j)`、`p@(f(x))` 语法拒绝。

边界属于整个维度类型：`@i -> A@[i = 0 => a, i = 1 => b]`。需要分组时写 `(@i -> A@[...])`；拒绝 `(@i -> A)@[...]`、`T@[...]` 及未分组的相邻边界子句。边界条件是独立 face 文法：单个维度名字上的端点等式、`&`、`|`、分组及空面 0／全体 1。不接受复合维度、`i = j`、face 否定或普通调用。逗号分隔边界分支。规范排版在 `@[` 前不留空格，但解析仍允许空白、注释和换行；`when` 精化与维度边界是独立构造。

`@<0>` 永远是层级实参，`@0` 永远是维度端点。允许 `X@<0>@1`、`(p@i).map@<u>[A]`；拒绝 `X@<0>@<1>`、`p@i@<u>` 和 `(X)@<u>`。`_` 可以是匿名维度 binder，不能是维度实参。名字绑定、内外层边界归属与多维部分应用见[结构维度规范](dimensions.md)。

## 回归与验证边界

`spec/conformance/cases/syntax/accept` 的源码与同名 `.cst.json` 保存去空白后的原始 CST；`ident`、字面量和运算符叶子保留源码文本。金树和结构对是仓库内部回归材料，不是实现必须提交的 AST。运行、更新与审阅见[贡献指南](../CONTRIBUTING.md#修改规范与案例)。

官方 Ohm 识别成功不证明类型、可见性、关系路径一致性、变型或证明义务成立。TextMate 高亮是容错呈现，不是语言识别权威。
