# 待定设计边界

这里记录仍会改变语言写法、程序含义或模块装配的选择。已经选定的规则按[规范入口](README.md)查找，推导与验证义务见[证明系统目标](proof-goals.md)。

## 类型族与结构字段的对应

`Option.monad.obj(X)` 在具名结构的定义中给出 `Option[X]`。对任意用户契约，仍需选择怎样指定这个投影、传入载体参数或提供显式对应证据。仅凭字段名 `obj` 无法确定类型族的含义。[S-family-obj](semantics.md#s-family-obj)

## 泛型推断的接受边界

[隐式输入](semantics.md#s-implicit-parameter)确定无推断来源时在声明处警告，[应用时](semantics.md#s-generic-inference)允许按位置补传，省略的参数须有唯一解。若 `F.obj(A)` 恒等于 `Int`，归约后这一位置不再提供 A 的约束。待细化的是如何判定高阶模式与依赖投影在归约后能提供哪些约束，如何在整条应用链中收集并求解，以及是否提供命名补传 `f[A = T]` 或交错参数组。

## 重载集的扩展边界

[封闭重载集](semantics.md#s-overload)已支持直接调用和运算符目标。是否允许显式选出某项作为函数值，以及选出时何时求值带作用的目标表达式，仍需决定。支持同一显式参数组内的依赖输入、将重载集用于 `as fn` 也需要各自的检查规则。当前通过具体函数或 lambda 传递回调。

此外，现行规则拒绝带未定隐式参数的泛型候选（如 `List.same`、`Vec.add`），且选择阶段不触发 `from` 精化（一旦 `/` 扩展为多候选重载，`6 / 2` 会失去 `Int.NonZero` 构造）。同时跨模块组合自定义数值类型的同名运算符目前只能整块重绑。待评估是否引入**两阶段无回溯分发**（阶段 1 剥离 `as super`／`from` 精化层并允许刚性名义构造头的互不重叠泛型候选，锁定唯一目标后再在阶段 2 执行 `S-app` 与精化证据检查），以及如何权衡最特化优先与跨模块扩展，避免按顺序回溯导致的证据敏感分发、错误遮蔽和指数级回溯。[S-overload](semantics.md#s-overload)、[S-operator](semantics.md#s-operator)

## 宇宙层级的可用性

Spore 当前采用非累积类型宇宙，且层级多态仅在声明级泛化、未解层级不默认为 `0`。作为通用语言，仍需评估这组选择对日常工程代码的负担：[S-universe-cumulativity](semantics.md#s-universe-cumulativity) 导致跨层容器和一等结构值（如 `Option.monad`、`Functor`）出现显式 `Lift` 或多层级参数膨胀。需要确定是否引入受限累积性或默认层级规则。

## 模块封装、不透明定义与原生接口

- [S-visibility](semantics.md#s-visibility) 规定公开类型引用的透明定义跨模块保持定义归约，但语言目前没有区分“导出可调用接口”与“导出可归约实现”的机制（如 `opaque` / `abstract`）。修改任意 `pub fn` 内部实现都可能破坏下游类型检查和独立编译边界，需设计显式的不透明边界。

### D2 纯编码的实现和核验

[平台装配](semantics.md#s-platform)已允许最终项目选择第三方运行时宿主。平台通过私有模块声明运行时操作。调度、取消与清理由 `task.run` 的[共用执行器](semantics.md#d-platform)负责，平台实现实际 I/O 与唤醒。确认一份实现来自所选包且满足签名，仍不足以证明它按约定操作设备。原生表示、版本选择与发布核验流程尚未统一。

标准库的 `os.encode_utf8` 仍按[声明完整性](semantics.md#s-definition-completeness)单独登记。仅凭 `List[Byte]` 无法排除把 `"A"` 编成 `[66]` 的错误实现。是否将纯编码移入可检查的库代码、如何验证字节级正确性，仍待决定。

## 异步任务抽象与资源清理

[task 模块](stdlib/task.md) 提供结构化任务、清理、状态机与驱动。[任务块](semantics.md#s-task)展开为库调用。以下三个问题分别涉及一次提交、一次资源使用和两步任务的组合。

### D1 这份结果属于哪一次提交

第一次读取同一路径时得到旧内容，第二次应当读到新内容。如果驱动复用编号 7，又送来第一次的结果，两次的编号、请求值和应答类型都相同。仅凭公开字段无法识别这份旧结果。

另一个风险是请求本身不同。`Completed.reply` 只保证符合它携带的 `ticket.request`。若 `Reply(true) = Int`、`Reply(false) = Bool`，只按编号接收会把布尔值交给等待整数的程序。待决定由[执行器](semantics.md#d-task)签发一次性凭证、由驱动提供来源证明，还是由驱动履行唯一性和防重放义务。即使能识别每次提交，实际读到的内容仍须由驱动保证。

### D3 关闭后谁阻止再次使用句柄

[`read_scoped`](conformance/cases/static/accept/task-basic.sp) 在关闭文件前读取内容，关闭后返回字符串。若使用体改为返回文件编号或捕获它的闭包，`Bracket` 仍会清理，外层却保留一个已失效的编号。系统把编号分配给另一个文件后，仅检查该编号当前是否打开也会出错。待决定由驱动同时检查编号与代次、在资源接口加入作用域借用，还是让类型系统普遍跟踪资源的消费。

### D4 一个任务能否先取得值再返回另一个任务作为数据

设 `issue(n)` 请求一个整数。先执行 `let n = await issue(1);`，随后写 `await issue(n + 1)` 得到整数。若改为 `issue(n + 1)`，外层应返回一份尚未执行的任务。前者的两步结果都在第 0 层，后者需要从第 0 层接到第 1 层。

[`Task.bind`](stdlib/task.sp) 的输入结果 `X` 与输出结果 `Y` 共用层级 `k`。构造子里的 `Inner`、`Branch` 和 `Item` 也固定在这个层级。待决定保持同层组合、提供显式提升，或将这些内部类型的层级与最终结果的层级分开。

[竞争启动、取消和清理期间的应答顺序](semantics.md#d-task)已确定。公平性、限流、超时接口和多协议组合仍待讨论。子进程的交互句柄、进程树回收范围、计算线程池与跨线程值的约束也未确定。

## 示例的模块依赖

[平台可见性](semantics.md#s-platform)已区分应用、平台专用包和普通库。跨包引用仍需确定包名、依赖清单的统一编码，以及怎样从入口找到特定版本的模块。实现装配时，列表字面量和库源码需要引用同一份标准 `List`，CLI 与应用也需要共享 `os.Path` 的身份。当前只支持 `import task;` 这样的单名模块导入。成员导入、点分模块路径、别名与再导出留待后续设计。模块内查找见 [S-container-scope](semantics.md#s-container-scope)，现有模块见[标准库规约](stdlib/README.md)。

## 证明与 Path

[自动擦除](semantics.md#s-erasure)按实现分析。未知回调按[显式承诺](semantics.md#s-erased-parameter)省去相应输入，其余输入保守保留。按具体回调特化属于可选优化。仍需决定 elaborator 如何传播 `UniqueId`／`UniquePath` 证据，以及哪些特定运输能在保持行为的证明下省去输入。当前的宇宙形成、同一类型和路径规则见 [S-universe](semantics.md#s-universe)、[S-id](semantics.md#s-id) 和 [S-path](semantics.md#s-path)。

## 完整立方计算

Cartesian-Minimal 已选定维度和 Kan 运算。`Pi`、`Sigma`、名义记录、归纳类型、`W`、`Id`、`Path` 与 `Type@<u>` 上还需逐项给出计算规则。运行时箭头 `A ~> B` 当前不参与立方 `Path` 的 `hcom`，未来若允许 `~>` 进入路径运输需单独给出纯语义模型。在不引入单价性与高阶归纳类型的前提下保留双相等（`Id` 与 `Path`）还是收束到观察相等／XTT，都需在核心形式化中确定。`builtin.path_to_id` 要求能沿路径运输 `Id` 族，同时保持 `Id.inductor` 的反身定义归约。是否引入满足 η 的原语提升 `ap_id`，让 `Id` 变型具有定义级复合，仍待决定。已有的端点与代入方程见[结构维度](dimensions.md#d-dimension)，保赋型与 Canonicity 的验证义务见[证明系统目标](proof-goals.md#结构维度的后续验证)。

## 子类型核心表示与接收者作用域

- 内核不保留原生子类型，泛型上界 `[T <: Base]` 在核心演算中的展开（隐式转换函数字典、多上界菱形相干性证明、对 `funext` 相等和擦除的影响）以及带 `+A` 归纳容器转换的隐式 `O(n)` 拷贝成本尚待明确。[S-relation-completeness](semantics.md#s-relation-completeness)、[S-variance](semantics.md#s-variance)
- 依赖函数变型要求域转换满足定义级复合，而 `List[+A]` 与 `Id` 仅具命题级复合，需明确该边界下的传递性规则。同时 `as super = f;` 登记 `R <: A` 却不继承 `A` 的成员，与 `type Child <: A` 的点号查找存在差异，需决定是否统一或保持区分。[S-record-projection](semantics.md#s-record-projection)
- [S-receiver-scope](semantics.md#s-receiver-scope) 仅在 `method` 中绑定 `self`，导致归纳类型上无法编写需要匹配自身的 `property`，也无法在 `property`／`as type`／`as fn` 中传递完整接收者；且裸名优先查实例成员可能被父类新增字段遮蔽。需重新评估 `self` 绑定与后缀 `when` 名字冲突的解法。

## 精化证据、算术规约与可控失败

- `when (C)` 位于 `Type@<0>` 且没有定义级证明无关，导致中性主语下作用域内出现两份同条件证据时 `_` 与 `from` 报歧义，基础值相同的精化记录也不能直接用 `refl` 判等；同时依靠局部未使用 `let` 绑定隐式喂给 `from` 证据搜索易与死代码检查冲突。需评估是否引入严格命题（`SProp`）或显式证据传递语法。[S-condition-evidence](semantics.md#s-condition-evidence)、[S-refinement](semantics.md#s-refinement)
- [builtin.sp](stdlib/builtin.sp) 中的 `Int.divide` 与 `Int.remainder` 目前缺少商余方程与余数界限等原语规约引理，算术精化也缺少线性算术等自动化支持。
- [S-safety](semantics.md#s-safety) 全局禁止运行时失败；作为通用语言，开发期断言或不可达分支是否在运行时箭头 `~>` 中通过显式原语提供可控出口，同时保持纯箭头 `A -> B` 的全安全性，仍待决定。

## 字面量扩展与解码

数字后缀、字符串前缀和转义的拼写已由文法识别。它们如何解析名字、选择类型与解释，以及普通字符串接受哪些转义、在哪个阶段诊断未知拼写，仍需用具体案例确定。[G-literals](syntax.md#g-literals)

## 模式、条件与覆盖

- 普通 `let` 已采用[单臂覆盖](semantics.md#s-match)。重复绑定、已有值比较和字段简写分别应如何检查？[G-patterns](syntax.md#g-patterns)、[S-refinement-pattern](semantics.md#s-refinement-pattern)
- 带臂匹配是否接受附加条件，条件失败后怎样继续匹配，又如何判定覆盖或诊断完全不可达的臂？既有的源码顺序和穷尽要求见 [S-match](semantics.md#s-match)。

## 循环与提前退出

`guard` 的失败分支应退出哪个目标？若加入 `assert`，如何表达静态证明义务或显式错误值？任何构建模式都须满足 [S-safety](semantics.md#s-safety)。还需定义 `return`、`break` 和 `continue` 的作用域。

对于 `while P = e`，需要规定每轮检查和成功绑定的范围。`for P in values` 可要求模式一定成功，也可允许跳过失配元素。其选择影响迭代协议、循环体、结果和累积状态。未证终止的循环须遵守 [S-termination](semantics.md#s-termination)。循环不变式与度量的具体写法仍待定。

## 状态、字段默认值与计算属性

- `Ref` 已支持运行时共享引用。是否提供可局部封闭的状态计算？若引入依赖字段原地更新，须说明别名与证据的有效期。
- 依赖字段类型下，默认项及其证据在哪个环境中检查？默认计算的纯性、顺序、次数和共享如何规定？现有字段初始化约束见 [S-member-defaults](semantics.md#s-member-defaults)。
- 一般良基关系与递减证据如何显式传入？跨模块的递归组如何复用已核验证据？[S-termination](semantics.md#s-termination)、[S-member-specialization](semantics.md#s-member-specialization)、[D-record](semantics.md#d-record)
