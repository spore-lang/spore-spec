# 待定设计边界

本文记录尚未确定的一般规则，以及已选定设计的同步状态。下文明确区分“已确定”与“仍须确定”；迁移记录不表示当前解析器或实现已经支持新设计。视图相容的消去、定义头子类型和 coercion 展开已经确定；其形式化与内核实现属于[证明系统目标](proof-goals.md)。

## 类型族与结构字段的对应

S-family-obj 已要求 Option 的 obj 对应 Option 的应用。仍需给出任意用户契约表达这种对应关系的方式：由契约指定投影、通过载体参数表达，或提供明确的对应证据。不能仅凭字段恰好叫 obj 推导语义。此问题不改变 `type F[A]: C` 的逐实例化归属与 `F: C` 的族级归属区别。

## 普通具名值的归属补全

S-membership-completion 当前允许具名容器侧项，但普通 `static x: C = C { ... };` 与名义类型／类型族的成员来源不同。需要确定 x 的既有实例字段如何满足新契约 D、补全附着于值还是绑定，以及别名与函数传递后的能力边界。现有例子采用类型项和类型族补全；不据此宣称一般值的补全模型已经完整。

## 泛型推断的接受边界

2026-11-22 的讨论确认以显式／隐式区分传参方式；隐式表示允许省略并尝试推断，不保证每次都能解出。2026-11-24 进一步确认显式参数使用 `()`，隐式参数沿用 `[]`，位置补传 `f[T]` 保留。省略与 `_` 请求自动求解，`@{}` 保留独立的交互目标。具体参数组、命名补传、函数类型／lambda 与记录构造边界尚未写入本规范。

[S-generic-inference](semantics.md#s-generic-inference) 已将推断义务放在调用处。声明合法性与省略后能否推断分别检查。位置补传沿用 [G-postfix](syntax.md#g-postfix)，实例搜索与运行时擦除各有独立的语义。独立隐式函数类型 `[A: Type] -> T`／`[A] -> T` 与隐式 lambda `[A] => e` 已合入具体语法；命名补传 `f[A = T]` 与交错参数组尚未写入本规范。

局部约束、期望类型引导和显式参数已经确定。仍须形式化整条应用链的约束收集、隐式实参插入、透明展开与统一策略。同一未展开头下为 `F.obj(?A)` 与 `F.obj(A)` 寻找代换，不等于假设 obj 单射；常值映射展开后若没有剩余约束，则须显式参数。例子 10 的 counting 用于检验这一边界。

列表字面量的期望类型、共同元素约束与空列表诊断已由 [S-list-literals](semantics.md#s-list-literals) 确定；`[[], ["run"]]` 必须接受，约束不足的独立空列表须补注解。这不一并决定一般高阶统一、容器字面量重载或泛化策略。

## 示例的模块依赖

2026-12-05 确定移除 `Prop` 宇宙与 `builtin.eq` 后，标准库只保留单文件模块 `builtin`（提供 MLTT 基础、`Refined`、立方路径 `Path` 与相关操作）和 `os`，不再拆分 `builtin/` 子目录。所有带 `primitive` 的声明都属于标准库的 `builtin` 模块，其他模块可调用公开的原语。单个名字的导入和再导出写作 `import` 和 `pub import`。

2026-12-08 确定默认加载规则：模块名保持单数 `builtin`（不加 `s`）。不写 `import` 时，每个模块的外层默认作用域自动预加载 `builtin` 的公开名字以及预设基础类型 `Int`、`Str`、`List` 和 `Type`，因此 `Path`、`refl`、`Bool`、`true`、`false`、`Refined` 等裸名可直接引用；模块名 `builtin` 本身不预加载，使用 `builtin.*` 须显式写 `import builtin;`。本地声明可以遮蔽预加载的裸名，语法固定展开的目标（如 `[]`、`~=`、`when`）仍指向标准库原声明。包名、清单和跨包解析装配仍待确定。[包、库与模块](stdlib/README.md#包库与模块)与[S-container-scope](semantics.md#s-container-scope)

列表字面量已固定到标准库的同一个 List 声明；仍须供应该标准库的包与预导入装配，不能按各模块的同名类型替换。此实现缺口不重新开放字面量的构造目标。

2026-11-15 确定 `os` 是标准库模块，CLI 属于 platform；Unix 路径与目录访问的首个切片见 [标准库规约](stdlib/README.md)。平台和应用引用同一个 `os.Path`，不各自定义同名路径类型。模块归属已确定，包位置、导入入口与实际宿主绑定仍是装配义务；当前不引入没有具体运行时职责的 `sys`。

## 宇宙层级的源码拼写

2026-11-15 确定声明层级使用 `@<...>` 并置于关键字后、名字前：`fn@<u> keep[A: Type@<u>](x: A) -> A { x }`、`type@<u> T`、`field@<u> f`。没有关键字的字段初始化以 `@<u> f[...]` 开头；归属补全条目以 `@<u>[...]` 开头。层级组属于独立层级上下文，不与 `[]`、`()` 项参数合并。调用处保持 `keep@<u>[A](x)`。省略整个层级实参组时按既有规则推断，不默认填 0。`p@i` 仍是维度应用，与层级实例化分别解析。边界排版采用 `@i -> A@[...]`，解析允许空白；`when` 与 `@[...]` 保持分开。

2026-12-05 进一步确定彻底移除独立 `Prop@<u>` 宇宙，全语言统一使用单一分层宇宙 `Type@<u>` 容纳数据、类型族、命题与证明证据，不再维护双宇宙或跨宇宙消去限制。运行时擦除作为独立于宇宙的机制留待后续设计（类似显式擦除模态），不再通过拆分 `Prop` 表达。

## 单宇宙与 Path

2026-12-05 确定移除 `Prop` 宇宙、`builtin.eq`（`Eq`）以及 `p.to_eq()` 桥接，全语言统一采用 `Type@<u>` 中的立方路径 `Path` 作为唯一相等类型族：

- 对于 `A: Type@<u>` 与 `a, b: A`，`a ~= b` 固定表示 `builtin.Path@<u>[A, a, b]: Type@<u>`，属于非结合保留中缀（优先级 30）。
- `a == b` 退回普通中缀运算符（prelude 优先级 50、左结合，允许在局部作用域重定义），不再固定表示相等类型。
- 路径操作全部扁平收归 `builtin` 顶层：`builtin.Path`、`builtin.refl`、`builtin.Subsingleton`、`builtin.UniquePath`、`builtin.squash`、`builtin.symm`、`builtin.congr_arg`、`builtin.funext`、`builtin.transport`、`builtin.transport_refl`、`builtin.compose`、`builtin.J` 与 `builtin.J_refl`。[builtin 模块源码](stdlib/builtin.sp)与[标准库接口](stdlib/README.md#路径与相等)

函数外延性直接由维度抽象实现为普通库函数 `builtin.funext(h) = @i => (x: A) => h(x)@i`，不需要额外 `funext` 公设。`builtin.compose` 基于 `builtin.transport` 定义。`builtin.transport` 直接支持运输任意 `Type@<v>` 依赖族（包括 `Vec[T, n]` 等数据族）。`builtin.J` 与 `builtin.J_refl` 是原语，不从连接运算派生。

### Cartesian-Minimal

2026-12-06 确定立方基线为 Cartesian-Minimal：

- 维度表达式只有 0、1 和维度名字。表面 `@[...]` 是端点面格。内核 cofibration 另含对角等式 `r = s`，不开放到源码面条件。
- Kan 契约是 `coe`、`hcom` 与宇宙上的 `fhcom`。不包含 `V`／`Glue`，因此没有单价性。
- 不设全局路径填充原语。`builtin.Subsingleton` 与 `builtin.UniquePath` 是库级谓词。同端点的两条路径不自动定义相等；给出 `UniquePath` 证据后可通过库函数 `builtin.squash` 构造它们之间的路径。[路径规则](semantics.md#s-path)
- `builtin.transport`、`builtin.transport_refl`、`builtin.J` 与 `builtin.J_refl` 是原语。`builtin.symm` 由 `transport` 定义。`refl`、`congr_arg`、`funext`、`compose` 与 `squash` 保持库定义。
- 同端点退化 `coe A r r a ≡ a` 属于 Kan 规则。常值类型族上的 `transport(F, refl, v) ≡ v` 不进入全局转换；`transport_refl` 给出一条路径。

### 擦除（待定）

证明成员与辅助参数的编译期擦除需要独立的擦除模态／数量标注机制，不能仅靠“属于哪一个宇宙”决定。`UniquePath` 证据在 elaborator 中的传播也尚未规定。

## 完整立方计算

[结构维度](dimensions.md)已确定 Cartesian 维度、端点面格、固定边界形状、结构参数隔离、多维部分应用和 β／η／边界方程。内核对角等式用于同端点 Kan 退化，不改变表面面条件。仍须给出 `Pi`、`Sigma`、名义记录、归纳类型、`W`、`Path` 与 `Type@<u>` 上的 `coe`、`hcom`、`fhcom` 规则，并验证保赋型、代入相容性与 Canonicity。

## 字面量扩展与解码（后续讨论）

文法已识别数字后缀、字符串前缀和转义拼写，尚须确定后缀／前缀的名称解析、类型与解释方式，普通字符串的转义集合，以及未知后缀、前缀和转义的诊断阶段。后续结合实际使用案例讨论；当前的语法接受不表示这些扩展已有可执行含义，也不预设插件或宏机制。

## 统一类型声明的迁移

2026-10-23 的设计讨论已确定统一使用 `type`：正文没有 `cases` 时是普通类型，显式空 `cases {}` 表示没有值的底类型。每个类型的直接正文至多有一个 `cases` 块，重复块报错；块内用 `case` 声明构造分支，分支名称不得重复。`cases` 继续作为透明分组，不增加命名空间层级；显式分支集合取代隐式根记录构造。普通空记录 `type Unit {}` 因而不同于 `type Empty { cases {} }`。

S-inductive、文法和案例已统一为 type／case，重复 cases 块改为拒绝。已确定保留显式子类型关系：空类型的无值性不自动建立到所有类型的子类型关系，显式关系仍须通过既有检查；空消去与子类型关系分别定义。嵌套 case 的正文继续允许 cases；索引分支暂沿用已有的 `case C <: Family[...]` 识别入口表达所属实例，最终索引展开仍须形式化。既有的分支类型身份、注入、公共实例要求和静态视图观察边界保持。声明拼写统一本身不新增正性算法、归纳原理或记录重建等式。

## 类型项归属与定义头关系声明

2026-11-14 的设计讨论确定：类型定义统一采用 `type SubMessage: C { ... }` 的形态。C 表示 SubMessage 作为项所归属的类型，类型定义中的 static 提供满足 C 要求的实际 field 值；该位置不表示宇宙层级，宇宙层级由推断得到。SubMessage 自己的数据实例字段与这份类型项结构的字段值分别检查；`SubMessage: C` 不推出 `SubMessage <: C`，也不推出 SubMessage 的数据实例属于 C。

2026-12-06 确定 `type`／`case` 定义头最多保留一条简写判断。多条判断由 `where` 引入，每条都写明主语。例如 `type A: B <: C` 容易让人把 B 读成后半段的主语，现写作 `type A where A: B, A <: C`。同类多目标也逐条写出，如 `type A where A: B, A: C`。参数约束是实例化的前提，当前类型项的归属及子类型关系由定义满足。见 [G-relations](syntax.md#g-relations) 和 [S-parameter-constraints](semantics.md#s-parameter-constraints)。

显式宇宙归属可放在名字后或 `where` 中。例如 `type A: Type@<1> where A: B` 同时检查类型形成的层级与结构归属。省略宇宙归属时仍按形成规则推断层级。

2026-12-10 确定[默认解释](semantics.md#s-interpretation)使用统一的 `as T = e;`。在 `x: A` 中，展开后的注解须属于某个宇宙。类型位置、调用位置和已知目标的检查共用单步选择规则。每处使用必须能唯一决定解释，泛型推断不搜索转换。结构归属与宇宙归属仍分别核验。

`static info: MessageInfo = MessageInfo { name: "文本消息" };` 与 `type Message1: MessageInfo { static name: String = "文本消息"; field content: String; }` 是独立定义。前者构造 MessageInfo 的普通项，后者定义 Message1 类型及其结构归属，字段同值不建立两者的类型身份关系。若另一结构声明了类型字段 target 和 `as Type = self.target;`，其值 s 在 `n: s` 中才会按这条规则解释为 `n: s.target`。字段名称本身没有特殊含义。

无附加要求的类型可以直接写 `type A;`。`type F[T] where F[T]: C` 检查每个合法应用的结构，整个族的归属另写 `F: C { ... };`。已有成员和目标默认值的核验见 [S-membership-completion](semantics.md#s-membership-completion)。索引分支的核心展开仍待形式化。

## 模式显式绑定的迁移与成员观察

模式的新绑定已确定逐处写 `let x`，例如 `Option.Some { value: let x }`；构造器头引用已有定义，`_` 不绑定。暂不提供 `.Some` 的上下文简写或 Optional 专用简写。G-patterns、Ohm 文法、案例与高亮已采用逐处 let 绑定，裸名字和旧字段简写不再隐式绑定。迁移还须明确字段简写、重复绑定、已有值比较、匹配臂附加条件的覆盖和计算规则，以及普通 `let` 解构如何复用逐处绑定与 [S-refinement-pattern](semantics.md#s-refinement-pattern) 的透明提升。旧 `{ x }` 字段简写不能未经重新设计便继续隐式引入 x。

[记录模式](semantics.md#s-match)只解构当前视图公开的独立 field。要匹配派生属性的值，显式写 `match e.p { ... }`。若 p 在父视图中是独立 field，则可在该父视图下解构。可匹配性不取决于内存布局。

## 条件匹配与重叠分支

2026-12-07 确定保留 `if`，更新 2026-11-29 暂缓简写的决定。2026-12-09 移除与之同义的二分 `match C { a } else { b }`，使 `match` 只保留带臂形式。`if` 展开成普通 `match e { P => result, ... }`。主语求值一次，按源码顺序执行第一条成功臂。带臂的匹配必须穷尽，允许重叠。显式条件直接匹配原主语，省略模式时使用静态类型的[默认匹配](semantics.md#s-default-match)，标准库 Bool 也遵循此规则。

完全不可达臂的诊断、匹配臂能否附加 guard、guard 如何参与覆盖仍须确定。若提供 guard，失败后应继续后续匹配臂。普通 case tree 不保证每条源码方程都定义成立，依赖索引及未知主语下的归约仍须与核心计算规则共同验证。

类型规则支持纯且可证明终止的计算。实现仍须确定如何核验跨函数和多态委托链的终止性。单步表达式能终止不足以证明整条委托链能停止。保留逗号短路、成功绑定和最终 `else` 的规则见 [S-if](semantics.md#s-if) 与 [D-if](semantics.md#d-if)。当前 `else` 分支不自动提供反证 `Holds(C) -> Empty`，后续是否对有限封闭归纳类型的单条件提供否定证据，以及是否为多参数独立证据类型增加表面简写（如 `holds C` 或库函数 `So`），均留待实际使用后再决定。

## 循环与提前退出

2026-10-23 的设计讨论将失败路径和断言检查分别交给独立的 `guard` 和 `assert`。原 guard 方案采用条件列表，失败分支须退出，成功绑定可用于后续代码。2026-11-29 的决定针对条件分支的首版源码形式。循环与提前退出仍须明确退出目标、`return`／`break`／`continue` 的形式和检查，以及 assert 的语法、失败行为和与构建模式的关系。运行时终止或发散都不能充当任意命题的证据。

此前讨论的 `while P = e { ... }` 每轮重新检查条件，失败结束循环，绑定只属于本轮成功路径。for 还须选择普通 `for P in values` 是否允许可失败模式并自动过滤，或要求普通遍历的模式一定成功、另以显式条件或循环体内 guard 表达筛选。省略 `case` 不自动决定这项行为。匹配臂的附加条件与独立 guard 语句是不同构造，须分别处理。

循环设计还须明确迭代协议、循环体与循环结果、块内顺序执行、累积状态及控制转移。有限数据上的遍历可用结构递归或 fold 表达，不要求先允许共享可变字段；一般 while 和可能无限的迭代器则涉及终止义务及运行程序边界。纯性与终止性是不同要求，不能因为循环无副作用就允许不终止计算进入证明。当前正式文法尚无 guard、assert、while、for 及 return／break／continue 控制结构，这些名字仍可作为普通标识符；上述设计未扩展基础子集或解析器。

## 字段的状态边界与默认值

基础子集的纯性尚不决定全语言是否要求纯不可变。需分别评估普通值的不可变性、局部受控状态、共享可变引用，以及底层原地优化；后者本身不要求源码具有可观察的修改能力。不可变值便于保持依赖类型和证明稳定，受控状态有利于算法表达与实现效率，普通可变字段则需要处理别名、读写效果和依赖成员的更新规则。这些取舍尚未确定。

2026-10-23 的设计讨论已确定保留可覆盖的字段默认值，并禁止默认初值访问或捕获正在构造的实例及其成员，包括通过其 property 或 method 间接访问。默认表达式仍可按通常的作用域与类型规则使用声明参数、外部常量、函数及其他完整值；不因此限定为字面量。此决定取代“允许字段默认值相互引用，再选择循环检查时机”的方案。默认初值与 property／method 的固定定义分别检查，后者可使用完整的 self。

这条限制不一并禁止字段类型依赖其他字段。依赖字段类型下默认项与证明证据的检查环境仍须明确；覆盖后仍须核验依赖证明。默认计算的纯性、求值次数、顺序、共享和失败处理也仍待确定。跨字段计算一次并保存的初值可由工厂显式提供，访问时派生的行为由 property 承担；二者不自动等价。构造时选用默认值、合法补全覆盖默认实现、构造后修改成员是不同能力。

## Property、method 与证明成员的迁移

2026-12-09 在固定 method 的基础上确定[派生成员与特化](semantics.md#s-member-specialization)。`property x: T = e;` 给出派生定义，method 是函数值 property 的简写。只有继承的独立 field 能被特化。固定后，构造者和后代不能再提供该成员。独立证据由 field 表达，派生证据由 property 或 method 给出，不恢复独立 law 声明。

选择派生成员须纯且可证终止，取函数值与调用分开检查。[动态语义](semantics.md#d-record)不承诺缓存。一般效果系统中如何表示函数调用的效果，以及对相互依赖的定义使用哪种终止性检查算法，仍待确定。

## 定义头子类型

2026-11-15 曾把子类型写成独立的 `impl A <: B;`。2026-12-06 确定关系写在 `type` 或 `case` 的定义头，`impl` 恢复为普通名字。多条关系使用[显式主语的 where 列表](#类型项归属与定义头关系声明)。`Child <: Parent` 继承父契约，未特化的 field 进入 Child 的布局。`Parent :> Existing` 用 Existing 已有能力或合法默认值满足 Parent。

内核采用 coercive elaboration。源类型和期望类型都确定且定义不相等时插入 `coerce_{S <: T}`，统一只求解相等。类型与分支参数默认不变，使用 `+A`／`-A` 显式声明协变／逆变并按 field、property、method 与分支中的极性核验（包括递归归纳容器）；递归 coercion 只有命题级 η。参数界限、关系命题和 case 索引仍使用 `<:`／`:>`。归属补全 `F: C { ... };` 维持现状，但不能补子类型。套件已覆盖 [S-where](semantics.md#s-where) 的[本地声明头检查](conformance/README.md#声明头检查)，完整的变型极性检查与 coercion 仍待实现。
