# Spore 语法速览

按“声明什么、属于谁、如何使用”分类。初学者先读[语言与演算导览](guide.md)。完整规则见[具体语法](syntax.md)与[语义](semantics.md)；尚未确定的规则集中在[待定设计](open-questions.md)。语法通过不等于类型或证明已核验。

本速览展示当前解析器的写法。2026-11-29 已定的[相等记号](open-questions.md#eqpath-与单向命题化)与[分支设计](open-questions.md#条件匹配与重叠分支)待源码工具迁移。

## 1. 容器与名字

每个源文件默认是一个模块，顶层直接写声明。嵌套容器使用 `module`，模块名使用小写。

| 写法 | 含义 |
| --- | --- |
| `import builtin.eq;` / `pub import builtin.eq.Eq;` | 引入模块或公开声明，加 `pub` 时按原身份再导出 |
| `module m { ... }` / `module m;` | 模块；分号表示空体 |
| `type T { ... }` / `type T;` | 类型；没有 cases 时有记录构造形式 |
| `type T { cases { case C; } }` | 显式分支集合，根没有本体构造器 |
| `type Empty { cases {} }` | 没有分支的无值类型，不等于空记录 |
| `case C { cases { case Leaf; } }` | cases 中的嵌套分支 |
| `static x: T = value;` | 容器侧绑定，类型可推断 |
| `fn f(x: A) -> B { body }` | static 函数绑定的语法糖，无隐式接收者 |
| `fn T.f(x: T) -> R { body }` | 模块为自己定义的类型族声明关联函数，在签名和正文中可直接引用同级类型 |
| `let x: T = value;` | 函数体或结果块中的局部绑定 |
| `axiom static p: P;` / `pub axiom fn p(x: A) -> P;` | 显式假设，没有计算规则 |
| `pub primitive static t: T;` / `primitive fn f(x: A) -> B;` | 仅在标准库 `builtin` 及其子模块中声明，将签名绑定到理论原语 |
| `pub` / `pub(package.internal)` | 公开／限定公开；声明默认私有 |

每个类型的直接正文至多一个 cases 块，块本身不引入名字层级或词法作用域。case 继承公共实例要求；cases 外的辅助 type 不自动成为分支。可见性标在 case 上。旧 inductive type、cases 内 type 和独立 law 声明已移除。

标准库从 `builtin` 再导出类型族 `Eq`、`Path`。用 `import builtin.eq;` 或 `import builtin.path;` 取得相应的短模块名。`builtin.eq.recursor` 带有 `primitive` 修饰符，同模块的 `builtin.eq.transport` 是调用它的普通函数。库外代码可以直接调用这两项公开接口。文件系统路径属于标准库的 `os.Path`。[标准库规约](stdlib/README.md)

`type`、`module`、`static`（包括 `fn`）属于容器侧，可以递归嵌套。文件顶层、模块体和类型体不直接接受 let；let 不接受 pub。容器中的类型别名写 `static T = expression;`，局部类型别名写 `let T = expression;`，不使用 `type T = expression;`。

`type T;` 是完整空记录定义；`static x: T;`、`let x: T;`、`fn f(x: A) -> B;` 仍须补齐唯一兼容定义。已有定义不能覆盖，未解洞或缺失证明不自动成为公设。

## 2. 实例成员

field 和 method 只能直接出现在类型或子类型关系的补全体中。初值／函数体内的结果块可以使用局部 let。

| 写法 | 含义 |
| --- | --- |
| `field x: T;` | 构造实例时必须满足的成员要求 |
| `field x: T = value;` | 可覆盖的字段默认初值 |
| `field f: A -> B;` | 普通函数字段，调用不额外注入 self |
| `method f(x: A) -> B { body }` | 选取时绑定 self，调用时执行 body |
| `field p: P;` / `field p: () -> P;` | 证明值／零参证明函数要求 |
| `method p() -> P { proof }` | 使用接收者的证明实现 |

field 可以承载数据、函数、类型和证明，不规定物理存储。字段默认初值不能访问或捕获正在构造的 self 及其成员；它仍可使用声明参数、外部函数和其他完整值。访问／调用时的计算与构造初值分别检查。property 的独立拼写仍待确定。

method 是返回绑定函数的计算 property 的语法糖，`obj.f` 不提前执行方法体，`obj.f(x)` 才执行。向上使用保留实际方法槽及配对接收者，不换回父默认实现；所得函数值按普通函数规则参与相等。覆盖后必须重新核验证明义务。

`obj.member` 只查当前接收者的契约，缺失时不换成它的类型项查找。隐式 Self 只提供接收者类型身份，不能用 `Self { ... }` 构造或选择 `Self.make`。需要保留实参类型时可写 `fn keep[T <: Base](x: T) -> T { x }`。

类型中的 `static`／`fn` 不继承，包括带 `axiom` 的声明。`Child <: Parent` 不提供 `Child.f` 或父 static 的裸名字。调用时显式写 `Parent.f(child)`，也可以在子类型中声明转发绑定。

## 3. 归属、子类型与参数

| 写法 | 含义 |
| --- | --- |
| `x: A` | 项 x 具有类型 A；A 本身须有宇宙归属 |
| `type T: C { static member: A = value; }` | 类型项 T 属于 C，自身 static 提供 C 的 field 值 |
| `type F[A]: C` | 每个应用后的类型项 F[A] 属于 C |
| `F: C { ... };` | 补全既有项／类型族 F 的归属，只补缺少的 static/fn |
| `impl Child <: Parent { ... };` / `impl Parent :> Child { ... };` | 既有类型之间的同向关系，必须核验证据与一致性 |
| `[T <: Base]` / `[T :> Base]` | 类型参数的上界／下界，不登记全局关系 |
| `[A, n: Nat]` / `F[Int, n]` | 声明隐式参数／按位置补传类型和值 |
| `fn@<u> f` / `f@<u>` | 声明层级参数／引用处实例化 |
| `Type@<u>` / `Prop@<u>` | 分层数据宇宙／命题宇宙；省略层级时推断 |

`fn id[A: Type](x: A) -> A { x }` 的 A 是隐式参数，x 是显式参数。`id(42)` 由实参的类型推断 A，`id[Int](42)` 直接给出 A，`id[_](42)` 在该位置请求推断。调用处约束不足时须补传。见 [S-generic-inference](semantics.md#s-generic-inference)。

`impl A <: B;` 检查已有实现，带正文的 impl 补齐缺失实现；二者都要求当前包拥有至少一端最外层名义构造器，并核验完整性与路径一致性。透明别名、重新导出和外部泛型中的本地参数不转移所有权。

普通 type 头不声明 `<:`／`:>`。类型的宇宙层级单独推断，`type T: C` 不用 C 指定层级。`T: C`、`T <: C`、`x: T` 是不同关系；T 的实例 field 不替代其类型项结构所需的 static。

`static info: MessageInfo = MessageInfo { name: "文本消息" };` 与一个同字段值的类型声明没有类型身份关系。`info.target` 若本身属于 Type／Prop，就可作为 `x: info.target` 的注解；不把 `x: info` 自动解释成该字段。

族级 `F: C` 与逐实例化 `F[A]: C` 分别核验。已有成员与采用的默认值不得在后续归属中重定义。`Child <: Parent` 和 `Parent: C` 不推出 `Child: C`，也不复制父 static。

普通类型进入归纳家族须指向具体分支；归纳根之间核验完整覆盖。索引分支目前保留 `case Nil <: Vec[A, zero];` 的所属索引入口，其最终展开仍在设计中。关系路径的一致性、所有权和成员义务见 [S-relation-completeness](semantics.md#s-relation-completeness)。

## 4. 构造、匹配与条件

| 写法 | 含义 |
| --- | --- |
| `Point { x: 1, y: 2 }` | 构造成员，逗号分隔 |
| `Option[Int].Some { value: 1 }` | 构造一个已声明分支 |
| `[]` / `[x]` / `[x, y,]` | 标准 List 字面量，允许尾逗号 |
| `obj.member` / `f(x)` | 选择成员／调用函数 |
| `(x)` / `()` / `(x,)` / `(x, y)` | 分组／零元组／单元素元组／二元组 |
| `(: A, : B)` | 元组类型；实参不会自动拆包 |
| `match pair { (let a, let b) => a }` | 逐处显式绑定，按顺序取首个成功臂 |
| `if P = e, condition { a } else { b }` | 从左到右短路的模式／Bool 条件列表 |
| `{ let x = value; result }` | 块末尾表达式是结果 |

构造头引用已有定义，模式新绑定写 let，`_` 不绑定；`Some { value: let x }` 与构造用的 `Some { value: x }` 不同。旧 `{ x }` 模式简写不再隐式绑定。记录模式的 `...` 忽略其余公开字段。布尔条件使用 if，裸 true／false 不是绑定模式。

match 必须穷尽，允许重叠臂且按源码顺序采用首个成功臂；不要求重叠臂结果一致。主语求值一次，只执行选中分支。模式只能观察静态类型公开的分支和成员，不能通过父视图恢复隐藏子类型；兜底不扩大权限。

条件右侧先在旧环境求值，成功绑定才供后续条件和成功正文使用；else 看不到它们。最终 else 必需。guard、assert、循环及提前退出的完整规则仍待设计。

列表字面量固定到标准库 List，不由同名用户类型截获。`[[], ["run"]]` 可由整体约束推断；无上下文的空列表须补注解，异质元素冲突须拒绝。`f[A]` 是泛型应用，`f([a])` 传入列表。详见 [G-list-literals](syntax.md#g-list-literals)。

表达式 `_` 请求自动推断；`@{}` 显式保留未完成义务，可用于表达式、类型或被调用者。每次出现独立，未解 Hole 不构成完成程序或证明。当前只接受完整的 `@{}`，花括号内部语法尚未设计；旧 `?` / `?name` 不再适用。详见 [G-holes](syntax.md#g-holes)。

## 5. Eq、Path 与精化

| 写法 | 宇宙与能力 |
| --- | --- |
| `a ~= b` / `Path@<u>[A, a, b]` | Type 中的具体路径，可作维度投射 |
| `a == b` / `Eq@<u>[A, a, b]` | Prop 中的相等命题，证据不可区分 |
| `path.refl[A, a]` | 停在 a 的常值路径，类型为 `Path[A, a, a]`。参数可推断时写 `path.refl` |
| `eq.refl(a)` | 直接构造 `Eq[A, a, a]` 的反身证明 |
| `p.to_eq()` | 显式命题化，同载体、同端点、同层级，丢弃路径信息 |
| `builtin.eq.recursor(base, h)` | 从反身情形 `base: C(a, eq.refl(a))` 推出命题 `C(b, h)`，可用 `[A, a, b, C]` 补传动机 |
| `builtin.eq.transport(h, pa)` | 沿 `h: Eq[A, a, b]` 把 `pa: P(a)` 搬到 `P(b)`，可用 `[A, a, b, P]` 补传命题族 |
| `@i => e` / `p@i` / `p@(i, j)` | 维度抽象／投射／多维投射 |
| `@i -> A@[i = 0 => a, i = 1 => b]` | 带端点边界的维度类型 |
| `A when P` | `Refined[A, P]`，保留基础值和 Prop 证据 |

当前文法中的 Eq 与 Path 记号固定。目标记号与普通运算符 `==` 的变化见页首。反身 Eq 证据写 `eq.refl(a)`，从给定路径取得 Eq 证据写 `p.to_eq()`。桥接是显式、单向的。Eq 证据用于命题中的替换，Type 族的数据运输使用 Path。

相等在确定载体／视图下判断：子类型相等向父类型保持，反向不成立。当前视图比较数据字段、绑定方法及公开分支，忽略 Prop 证据；Path 本身属于 Type，不能一并忽略。方法仅命题相等时不能直接使用 path.refl。

`Int when self > 0` 的 Bool 条件展开为 `(self > 0) == true`。构造须提供有效证明，使用 `.value` 显式取得基础值。精化不自动登记全局子类型或隐式弱化。

维度不是普通值。`@<u>` 指定层级，`@i` 投射维度，`X@<0>@1` 先实例化再投射；边界属于维度 binder。完整维度规则见[结构维度](dimensions.md)，剩余内核工作见[证明系统目标](proof-goals.md)。
