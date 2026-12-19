# Spore 语法速览

按“声明什么、属于谁、如何使用”分类。初学者先读[语言与演算导览](guide.md)。完整规则见[具体语法](syntax.md)与[语义](semantics.md)；尚未确定的规则集中在[待定设计](open-questions.md)。语法通过不等于类型或证明已核验。

本速览展示当前解析器的写法。在 `Type@<u>` 中，`~=` 表示 `Id`，`~~` 表示 `Path`。`==` 是普通中缀运算符。`if` 是唯一的两路条件；带臂的 `match` 不查默认匹配。

## 1. 容器与名字

每个源文件默认是一个模块，顶层直接写声明。嵌套容器使用 `module`，模块名使用小写。

| 写法 | 含义 |
| --- | --- |
| `## A distance in meters.`、`@doc("A distance in meters.")` | 在声明头之前写[文档和属性](syntax.md#声明属性) |
| `import task;` | 只引入模块名，通过 `task.Task` 等限定名使用其公开声明 |
| `module m { ... }` / `module m;` | 模块；分号表示空体 |
| `type T { ... }` / `type T;` | 普通类型，省略 cases 时有记录构造形式 |
| `type T { cases { case C; } }` | 显式分支集合，根没有本体构造器 |
| `type Empty { cases {} }` | 没有分支的无值类型，不等于空记录 |
| `case C { cases { case Leaf; } }` | cases 中的嵌套分支 |
| `static x: T = value;` | 容器侧绑定，类型可推断 |
| `A -> B` | 普通数学函数，保证纯且终止。运行时副作用或可能发散使用 `~>` |
| `fn f(x: A) -> B { body }` | 块体绑定 x，末尾表达式给出调用结果 |
| `static f: (x: A) -> B = g;` | 直接绑定函数值 g |
| `type T { pub fn f(x: T) -> R { body } }` | 在类型声明体内定义关联函数，通过 `T.f(x)` 调用 |
| `let x: T = value;` | 函数体或结果块中的局部绑定 |
| `axiom static p: P;` / `pub axiom fn p(x: A) -> P;` | 显式假设，没有计算规则 |
| `primitive type T { ... }` / `primitive fn f(x: A) -> B;` / `primitive static t: T;` | 仅在标准库 `builtin` 模块中声明，将签名绑定到理论原语 |
| `pub` / `pub(package.internal)` | 公开／限定公开；声明默认私有 |

每个类型的直接正文至多一个 cases 块，块本身不引入名字层级或词法作用域。`case` 继承所属类型的可见性，不单独标注 `pub`。case 继承公共实例要求；cases 外的辅助 type 不自动成为分支。旧 inductive type、cases 内 type 和独立 law 声明已移除。

标准模块 `builtin` 的公开名字默认可用，包括基础类型、`Refined`、`Id`、`Path` 和 `funext`。`refl(a)` 通过透明别名展开为 `Id.refl(a)`。使用 `builtin.*` 限定名须显式写 `import builtin;`。文件系统路径属于 `os.Path`。详见 [S-container-scope](semantics.md#s-container-scope) 与[文法预设](grammar/prelude.sp)。

`type`、`module`、`static`（包括 `fn`）和 `overload` 属于容器侧，可以递归嵌套。文件顶层、模块体和类型体不直接接受 let；let 不接受 pub。容器中的类型别名写 `static T = expression;`，局部类型别名写 `let T = expression;`，不使用 `type T = expression;`。

`type T;` 是完整空记录定义；`static x: T;`、`let x: T;`、`fn f(x: A) -> B;` 仍须补齐唯一兼容定义。已有定义不能覆盖，未解洞或缺失证明不自动成为公设。

### 运算符登记

| 写法 | 含义 |
| --- | --- |
| `prefix:70 "-" = negate;` | 前缀，`-x` 调用 `negate(x)` |
| `pub overload add { Int.add; Nat.plus; }` | 封闭候选集，`add(x, y)` 按有序输入选择 |
| `infixl:60 "+" = add;` | 左结合，与 `add(x, y)` 共用候选 |
| `infixl:60 "+" = overload { Int.add; Nat.plus; };` | 只为该符号登记匿名集合 |
| `infixr:80 "**" = power;` | 右结合，`a ** b ** c` 读作 `a ** (b ** c)` |
| `infix:50 "==" = eq.test;` | 非结合，`x == y` 调用传入的比较器 |
| `infixl:60 "<+>" = (x: Int, y: Int) => f(x, y);` | `=` 登记目标，`=>` 引入 lambda 体 |

[具名重载集](syntax.md#g-overload)只可直接调用或作为整个运算符目标。先按元数筛选，优先逐项定义相等，否则要求唯一可上行的候选。预期结果不参与选择。传回调可写 `(x, y) => add(x, y)` 或直接传 `Int.add`。

预设比较都非结合。连续比较写 `if (x < y, y < z) { true } else { false }`。局部登记遮蔽同一符号同一角色的整条外层登记。[分组](syntax.md#g-precedence)与[候选选择](semantics.md#s-overload)先后进行。

### 纯度与终止

| 写法 | 读法 |
| --- | --- |
| `A -> B`、`A -[Pure]-> B` | 纯全函数，可进入类型、精化与证明 |
| `A ~> B`、`A -[Runtime]-> B` | 运行时函数，允许宿主能力、`Ref` 与可能发散 |
| `A -[p]-> B -[q]-> C` | 第一次调用纯度为 `p`，第二次为 `q` |
| `A -[p \/ q]-> B` | 合并两个纯度（`Pure \/ Runtime = Runtime`） |
| `fn apply[p: Purity](f: () -[p]-> Int) -[p]-> Int { f() }` | 用 1-bit 纯度多态传播回调纯度 |
| `Ref.new(0)`、`Ref.get(r)`、`Ref.set(r, 1)` | 运行时可变单元原语（需在 `~>` 中调用） |
| `task { let x = await f(); x }` | [纯异步任务块](syntax.md#g-task)，按从左到右展开为 `task.Task.bind`／`done` |
| `task.Task.with_resource(acq, use, rel)` | 原子获取资源并保证执行不可中断 `task.Cleanup` |
| `task.Task.race(a, b)` / `task.Task.all(xs)` | 结构化并发竞争与有序收集，取消败者并完成清理 |
| `task.Machine { initial, update }` | 长期无界交互程序的纯状态机，配合 `task.run_machine` 驱动 |
| `decreases n`、`decreases (m, n)` | 在纯函数定义体前给出下降度量 |

所有箭头都禁止运行时失败。整数 `/`、`%` 要求 `Int.NonZero`，可在 `if Int.is_nonzero(y)` 的成功分支使用 y。余数非负。见[整数除法](semantics.md#s-integer-division)。

在要求 `Pure` 的位置调用 `~>` 或未证终止递归时静态报错。[语法](syntax.md#g-purity)与[判断规则](semantics.md#s-purity)

## 2. 实例成员

field、property 和 method 只能直接出现在类型或分支中。初值／函数体内的结果块可以使用局部 let。

| 写法 | 含义 |
| --- | --- |
| `field x: T;` | 构造实例时必须满足的成员要求 |
| `field x: T = value;` | 可覆盖的字段默认初值 |
| `erased field h: P;` / `pub erased field h: P = e;` | 运行时擦除的实例字段，不在运行时读取或存储载荷 |
| `field f: A -> B;` | 普通函数字段，调用不额外注入 self |
| `property x: T = e;` | 可直接引用实例成员的固定派生值，不能作为构造实参 |
| `property map: [B] -> (A -> B) -> Option[B] = e;` | 函数值的隐式参数写在冒号右侧 |
| `method map[B](f: A -> B) -> Option[B] { body }` | 隐式参数写在方法名后，`obj.map` 绑定接收者，`obj.map(f)` 执行 |
| `field p: P;` / `field p: () -> P;` | 证明值／零参证明函数要求 |
| `method p() -> P { proof }` | 类型封闭后检查的证明方法，不参与对象相等 |

只有方法在签名和定义体中为当前实例绑定 `self`。裸名先查局部绑定，再查实例成员和外层作用域。类型侧值写成 `Mapper.op`，不能遮蔽当前类型名。见[实例作用域](semantics.md#s-receiver-scope)。

field 可以承载数据、函数、类型和证明，不规定物理存储。默认初值不能访问或捕获正在构造的 self 及其成员。property 必须有类型和定义体，取值须纯且可证终止。完成名字解析后，`method f() -> T { b }` 展开为 `property f: () -> T = () => { b };`。[声明语法](syntax.md#g-scope-declarations)和[成员选择](semantics.md#s-member-lookup)

只有继承来的独立 field 可改写默认值或[特化](semantics.md#s-member-specialization)。例如父类型的 `field read: () -> Int;` 可由子类型的 `method read() -> Int { self.stored }` 满足。特化后不再要求构造者提供 read，后代也不能再用任何实例声明改写它。允许独立选择的行为保留为函数 field。

`obj.member` 只查当前接收者的契约，缺失时不换成它的类型项查找。隐式 Self 只提供接收者类型身份，不能用 `Self { ... }` 构造或选择 `Self.make`。需要保留实参类型时可写 `fn keep[T <: Base](x: T) -> T { x }`。

类型中的 `static`／`fn` 不继承，包括带 `axiom` 的声明。`Child <: Parent` 不提供 `Child.f` 或父 static 的裸名字。调用时显式写 `Parent.f(child)`，也可以在子类型中声明转发绑定。

## 3. 归属、子类型与参数

| 写法 | 含义 |
| --- | --- |
| `x: A` | 项 x 具有类型 A；A 本身须有宇宙归属 |
| `type T: Type@<u> { ... }` | 约束类型项 T 的宇宙，省略时推断层级 |
| `type A where A: Type, A <: C { ... }` | 检查 A 的宇宙和实例到 C 的子类型关系 |
| `type F[T] where T <: Base, F[T]: Type { ... }` | 约束 T 的上界及应用后 F[T] 的宇宙 |
| `type F { pub static view: C = C { ... }; }` | F 提供一个具名结构值 `F.view` |
| `F.view: C;` | 检查既有项的类型，不增加成员 |
| `type Child <: Parent { ... }` | 在 Child 的原定义中声明父类型，由 coercion 展开 |
| `type Box[+A: Type]` / `type Sink[-A: Type]` | 声明端显式协变／逆变参数；不标 `+`／`-` 默认不变 |
| `[T <: Base]` | 类型参数的上界，不登记全局关系 |
| `[A, n: Nat]` / `F[Int, n]` | 声明隐式参数／按位置补传类型和值 |
| `[A: Type] -> B` / `[A] => e` | 一等隐式函数类型与隐式 lambda（`static`／`let` 不在名字后附带 `[...]`） |
| `fn@<u> f` / `f@<u>` | 声明层级参数／引用处实例化 |
| `Type@<u>` | 普通类型的分层宇宙，省略层级时推断 |
| `[p: Purity]` | [静态二值纯度参数](semantics.md#s-purity)（`Pure`／`Runtime`），无宇宙层级 |

`fn id[A: Type](x: A) -> A { x }` 的 A 是隐式参数，x 是显式参数。`id(42)` 由实参的类型推断 A，`id[Int](42)` 直接给出 A，`id[_](42)` 在该位置请求推断。[声明处](semantics.md#s-implicit-parameter)确定没有推断来源时只警告，无法判断时暂不警告。`[X: Type] -> Type` 合法，能否推断 X 取决于展开后的约束。`combine[m: Monoid](x: m, y: m) -> m` 只暴露载体时可用 `combine[addition](6, 7)` 指定结构，也可以将 `m` 声明为普通参数。`Element[m]` 则能从索引确定整份结构。省略实参或写 `_` 时必须有唯一解。见 [S-generic-inference](semantics.md#s-generic-inference)。

父类型只能在子类型或分支的原定义中声明。多条关系写作 `type Child where Child <: P, Child <: Q`。子类型继承父契约，只有未特化的 field 进入新布局。适配既有类型时可定义包装类型或显式转换函数。内核在检查边界插入 `coerce_{S <: T}`，不保留原生子类型。类型参数默认不变，使用 `+A`／`-A` 显式声明协变／逆变并按 field、property、method 与分支签名中的极性核验，见 [S-variance](semantics.md#s-variance)。

`type` 和 `case` 的名字及参数后最多简写一条判断。其余判断放在同一个 `where` 列表中，每项都写明主语，用逗号分隔，允许尾逗号。类型项与分支的 `:` 只约束宇宙。`type Nat: Monoid[Nat]` 会被拒绝。见 [G-relations](syntax.md#g-relations)。

每个类型或分支最多声明一条[类型解释和一条函数解释](semantics.md#s-interpretation)。只在需要类型或直接调用时隐式展开一步。普通值传递保留原项，传递函数值用具名成员。

| 声明 | 用法 | 展开 |
| --- | --- | --- |
| `as type = target;` | `x: s`、`List[s]` | `x: s.target`、`List[s.target]` |
| `as fn = apply;` | `s(x)` | `s.apply(x)` |

可选的结果注解写在冒号后，例如 `as type: Type@<0> = target;`、`as fn: A -> B = apply;`。省略时须能在声明处推断。`Nat.additive` 与 `Nat.multiplicative` 是两个具名值，调用者明确选择其中之一。族级值如 `Option.monad`，依赖类型参数的值如 `F[Int].applied`。子类型不继承父类型的 static。

普通类型进入归纳家族须指向具体分支；归纳根之间核验完整覆盖。索引分支目前保留 `case Nil <: Vec[A, zero];` 的定义头子句，其最终展开仍在设计中。coercion 的一致性与成员义务见 [S-relation-completeness](semantics.md#s-relation-completeness)。

## 4. 构造、匹配与条件

| 写法 | 含义 |
| --- | --- |
| `Point { x: 1, y: 2 }` | 构造成员，逗号分隔 |
| `Option[Int].Some { value: 1 }` | 构造一个已声明分支 |
| `[]` / `[x]` / `[x, y,]` | 标准 List 字面量，允许尾逗号 |
| `[A] -> R` / `[A] -[p]-> R` | 箭头前的独立方括号组只接受非空隐式参数组 |
| `xs[i]` | 补传隐式参数 i。索引访问使用容器提供的方法 |
| `obj.member` / `f(x)` | 选择成员／调用函数 |
| `(x)` / `()` / `(x,)` / `(x, y)` | 分组／零元组／单元素元组／二元组 |
| `(:)` / `(: A,)` / `(: A, : B)` | 零元组／单元素／多元素元组类型；实参不会自动拆包 |
| `match pair { (let a, let b) => a }` | 逐处显式绑定，按顺序取首个成功臂 |
| `if (P = e, condition) { a } else { b }` | 元组从左到右短路匹配，允许省略外括号 |
| `let P = e;` | 与单臂 `match` 相同，须静态覆盖所有输入 |
| `true` / `false` | 在 `Bool` 下分别与 `Bool.True {}` / `Bool.False {}` 定义相等 |
| `match Bool.True {};` | 类型直接指定成功模式 |
| `match Status { code: 0 };` | 直接匹配当前实例的独立字段 |
| `if can_access(s) { a } else { b }` | 显式调用谓词，用结果类型的默认模式判断 |
| `{ let x = value; result }` / `{ f(); }` | 前者返回 result，后者执行调用后返回 `()` |

构造头引用已有定义，模式新绑定写 let，`_` 不绑定；`Some { value: let x }` 与构造用的 `Some { value: x }` 不同。记录模式的 `...` 忽略其余字段。裸 true／false 不是绑定模式。

[默认匹配](semantics.md#s-default-match)只写 `match P;`，不加 `pub`。构造头静态确定，模式内不能绑定名字。一个静态视图至多有一个默认模式。归纳根的模式在嵌套的 `case` 上特化，分支不得覆盖。普通子类型和投影不继承模式。

match 必须穷尽，允许重叠臂且按源码顺序采用首个成功臂；不要求重叠臂结果一致。直接匹配元组表达式时，各分量抵达才求值，跨臂共用。先把元组存入变量会严格构造全部分量。已保存的元组按分量的默认模式匹配。记录模式只能点名当前视图中此处可见的独立 field。匹配派生值写 `match e.p { ... }`。分支模式不能通过父视图恢复隐藏子类型，兜底不扩大权限。

条件右侧先在旧环境求值，成功绑定才供后续条件和成功正文使用；else 看不到它们。最终 else 必需。guard、assert、循环及提前退出的完整规则仍待设计。

列表字面量固定到标准库 List，不由同名用户类型截获。`[[], ["run"]]` 可由整体约束推断；无上下文的空列表须补注解，异质元素冲突须拒绝。`f[A]` 是泛型应用，`f([a])` 传入列表。详见 [G-list-literals](syntax.md#g-list-literals)。

表达式 `_` 请求自动推断；`@{}` 显式保留未完成义务，可用于表达式、类型或被调用者。每次出现独立，未解 Hole 不构成完成程序或证明。当前只接受完整的 `@{}`，花括号内部语法尚未设计；旧 `?` / `?name` 不再适用。详见 [G-holes](syntax.md#g-holes)。

## 5. 同一类型、路径与精化

| 写法 | 能力 |
| --- | --- |
| `a ~= b` / `Id@<u>[A, a, b]` | `builtin.Id` 形成的同一类型，位于 `Type@<u>` |
| `a ~~ b` / `Path@<u>[A, a, b]` | `builtin.Path` 形成的立方路径类型，位于 `Type@<u>`，可作维度投射 |
| `a == b` | 普通中缀比较运算符（预设优先级 50、非结合），可重定义 |
| `refl(a)` / `Path.refl(a)` | 分别构造 `a ~= a` 的证据与 `a ~~ a` 的常值路径 |
| `Subsingleton[A]` / `UniqueId[A]` / `squash` | `builtin` 中关于任意两项相等与 `Id` 唯一性的谓词与压缩函数 |
| `UniquePath[A]` / `path_squash` | 同端点路径唯一性的谓词与压缩函数 |
| `funext(h)` / `function_path_from_pointwise(h)` | 前者由逐点同一证明推导函数同一，后者由逐点路径构造函数路径 |
| `transport(F, p, v)` / `path_transport(F, q, v)` | 分别沿 `Id` 或 `Path` 把 `v: F(a)` 搬到 `F(b)` |
| `compose(p, q)` / `Id.inductor(motive, base, proof)` | `Id` 的传递与依赖消去，`Id.inductor(motive, base, Id.refl(a)) ≡ base` |
| `path_compose(p, q)` / `Path.inductor(motive, base, path)` | `Path` 的复合与依赖消去，反身计算由 `Path.inductor_refl` 给出路径见证 |
| `id_to_path(p)` / `path_to_id(q)` | `Id` 与 `Path` 之间的显式转换 |
| `@i => e` / `p@i` / `p@(i, j)` | 维度抽象／投射／多维投射 |
| `@i -> A@[i = 0 => a, i = 1 => b]` | 带端点边界的维度类型 |
| `A when p -> B when q` | 读作 `(A when p) -> (B when q)`。精化整个函数写 `(A -> B) when q` |
| `A when e` | 依据 e 的静态类型补出默认模式，要求匹配成功 |
| `A when (p = e)` | 显式匹配基础值，如 `Int when (47 = self)` |
| `A when (C1, C2)` | 一层精化，前项的模式绑定可用于后项 |
| `when (C1, C2)` | 当前作用域中元组匹配的成功证据类型，属于 `Type@<0>` |
| `h: when (b)`（`b: Bool`） | h 是 b 匹配 `Bool.True {}` 的证据 |
| `if h: C` / `if h: (C1, C2)` | 成功分支绑定正证据，失败分支绑定整组反证 |
| `as super = raw;` | [投影](semantics.md#s-record-projection)到字段类型并允许基础模式，不自动构造 |
| `refines raw;` | 同样的投影和基础模式，另允许[按期望类型引入](semantics.md#s-refinement-intro)；其余独立字段须为擦除见证，不取默认值 |
| `Refined[A, P]` | 保存 `value: A` 和擦除字段 `erased field valid: P(value)`，允许任意类型族 P |

预设前缀 `-` 的优先级为 70，`-a * b` 读作 `(-a) * b`。中缀减法的优先级为 60。两个相等中缀的优先级均为 30，非结合。检查器使用的定义相等 `≡` 只出现在规则说明中。

相等在确定载体／视图下判断：子类型相等经 coercion 向父类型保持，反向不成立。相等与重建都保留当前视图的分支和全部独立 field，包括私有字段。property 和 method 不单独比较，转换后成为父 field 的值在父视图参与比较。同端点的两条 `Id` 或两条路径都不自动定义相等；分别在给出 `UniqueId` 或 `UniquePath` 后通过 `squash` 或 `path_squash` 构造高阶证据。证明 field 仅命题相等时不能直接使用 `refl`。

`when` 中的计算须纯且可证明终止。匹配成功给出 `Unit`，失败给出 `Empty`。检查精化和证据实参 `_` 时可复用局部绑定、分支事实与目标实际引用的记录投影所携带的条件证据。观察 `b: Byte` 时，`47` 匹配基础整数，`let x` 保留整个 `Byte`。在期望 `Int` 的位置传 b 会插入 `.value` 投影。[精化规则](semantics.md#s-refinement)

`(x: Int, erased h: Int) -> Int` 与 `pub erased field valid: P(value);` 要求实现[不在运行时读取相应参数或字段](semantics.md#s-erased-parameter)，并支持在 `Empty` 上做零分支空消去 `match h {}`。该承诺也适用于未知回调与独立编译布局。未标注的参数和字段由[自动擦除](semantics.md#s-erasure)分析，未知用途保守保留。参数分组仍决定调用写法。即便 `ignore` 不读取参数或字段被擦除，`ignore(Ref.get(cell))` 及字段初值仍须按[原顺序](semantics.md#d-erasure)执行。

维度不是普通值。`@<u>` 指定层级，`@i` 投射维度，`X@<0>@1` 先实例化再投射；边界属于维度 binder。完整维度规则见[结构维度](dimensions.md)，剩余内核工作见[证明系统目标](proof-goals.md)。
