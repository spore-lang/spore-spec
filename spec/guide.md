# 读懂与使用 Spore：语言和演算导览

Spore Lang 用来写程序、类型和性质；Spore Calculus 用来把“这个项为什么有这个类型”“这两个项为什么算作相同”写成明确的判断。Spore Lab 是运行演算实验、查看推导和复核产物的工具。

导览依据当前已确定的表面设计，按程序、演算和实际运行的顺序展开。语言的语法与语义以 [Spec](README.md) 为准。文中的 `.sp` 程序按规范文法识别，演算实验按所选 Lab 配置执行。

## 1. 先读一个小程序

```spore
fn@<u> identity[A: Type@<u>](value: A) -> A { value }

static answer: Int = identity[Int](42);
```

identity 有宇宙层级参数 u、隐式类型参数 A 和显式输入 value。value 的类型是 A，函数体直接返回 value。

第二行定义的 answer 具有 Int 类型。`identity[Int](42)` 按位置给出 A 再输入 42。写成 `identity(42)` 或 `identity[_](42)` 时，调用处从 42 的类型推断 A 为 Int。层级实参单独推断，未解层级不会默认为 0。必要时可写 `identity@<0>[Int](42)`。

先看这几种写法。

| 记号 | 读法 | 例子 |
| --- | --- | --- |
| `x: A` | x 具有类型 A | `answer: Int` |
| `A -> B` | 输入 A，返回 B 的纯全函数 | `Int -> Int` |
| `A ~> B` | 输入 A，返回 B 的运行时函数 | `() ~> Int` |
| `A -[p]-> B` | 纯度参数化的函数箭头 | `() -[p]-> Int` |
| `x => body` | 接收 x、计算 body 的函数值 | `x => x` |
| `=` | 定义或填入值 | `static answer = 42;` |

类型和值都能出现在表达式中，但角色由类型检查区分。`Int` 是类型，`42` 是该类型的值；名字大写本身不构成类型判断。统一排版为 `x: A`，冒号前没有空格、后有一个空格；匿名元组保留逗号后的间隔，例如 `(: A, : B)`。

## 2. 声明放在哪里，名字属于谁

每个文件本身就是模块；`module` 可以再组织嵌套名字。模块与类型中的值用 `static`，函数用 `fn`；函数体里的临时名字用 `let`。结果块末尾没有分号的表达式给出返回值。非空块以语句或声明结束时返回 `()`。

```spore
module arithmetic {
    pub fn add(left: Int, right: Int) -> Int { left + right }
}

fn twice(value: Int) -> Int {
    let result: Int = arithmetic.add(value, value);
    result
}

static answer: Int = twice(21);
```

声明默认私有。这里 arithmetic 内的 add 用 `pub`，因此外部可以选择 `arithmetic.add`。`pub(package.internal)` 可以限定公开范围。导入只绑定模块名。例如写 `import task;` 后用 `task.Task` 访问公开声明。

`fn` 在容器侧定义函数，没有隐式 self。签名中的参数可以直接用在块体里。要给已有函数取另一个名字，用 `static`。

```spore
fn other_two() -> Int { 2 }
static two: () -> Int = other_two;
fn increment(n: Int) -> Int { n + 1 }

static answer: Int = increment(two());
```

`two` 和 `other_two` 都是 `() -> Int`。`two()` 得到整数 2，`increment(two())` 把这个值绑定到 n，得到 3。见[函数绑定的展开](semantics.md#s-container-scope)。

`fn f(x: A) -> B;` 等待同一作用域内的定义。要明确引入公设，在 `fn` 或 `static` 前写 `axiom`。

```spore
pub axiom fn test(x: Bool) -> Bool;
axiom static witness: (1 ~= 1);
```

只有标准库的 `builtin` 模块可以声明原语。同一类型写作 `x ~= y`，也可写出完整类型 `Id[A, x, y]`。`refl(x)` 见证 `x ~= x`。立方路径写作 `x ~~ y`，`Path.refl(x)` 给出常值路径。两套写法都可以直接使用。显式 `import builtin;` 后还可以通过限定名访问标准库声明。[builtin 源码](stdlib/builtin.sp)

```spore
import builtin;

fn@<u> same[A: Type@<u>](x: A) -> builtin.Id@<u>[A, x, x] {
    builtin.Id.refl@<u>[A](x)
}
```

## 3. 数据、成员与分支

```spore
type Point {
    pub field x: Int;
    pub field y: Int;
    pub property sum: Int = x + y;
    pub method shift(dx: Int) -> Point { Point { x: self.x + dx, y: self.y } }
    pub fn origin() -> Point { Point { x: 0, y: 0 } }
}

static p: Point = Point { x: 20, y: 22 };
static total: Int = p.sum;
static move: Int -> Point = p.shift;
static shifted: Point = move(1);
static origin: Point = Point.origin();
```

- `field` 是实例应提供的成员；构造时用 `x: 20` 填值，可以有经过检查的默认值。
- `property` 可用裸名读取实例成员，只有方法能用 `self` 引用当前实例。`p.sum` 得到 42，构造 Point 时不能另填 sum。
- `method` 是定义函数值 property 的简写。`p.shift` 绑定了 p，`move(1)` 与 `p.shift(1)` 得到同一个点。
- `fn origin` 属于类型项 Point，调用写 `Point.origin()`。`p.origin()` 不会自动改查 Point。
- `Point` 是类型项，`Point { ... }` 是 Point 的实例。相同拼写中的花括号承担构造，不是函数调用。

子类型可以用 property 或 method 固定继承的 field。已固定的成员不能再次改写，兄弟类型仍可各自实现同一要求。

```spore
type HasArea { pub field area: Int; }

type Rectangle <: HasArea {
    pub field width: Int;
    pub field height: Int;
    pub property area: Int = width * height;
}

type Square <: Rectangle {
    pub field side: Int;
    pub property width: Int = side;
    pub property height: Int = side;
}

static square = Square { side: 3 };
static rectangle: Rectangle = square;
static shape: HasArea = rectangle;
```

Square 只需提供 side。转换到 Rectangle 得到宽和高各 3，继承的面积公式算出 9。转换到 HasArea 只保留 area，不能从中取出 side。函数 field 的特化见[读取器案例](conformance/cases/dynamic/ok/reader-specialization.sp)。

`Self` 表示派生成员的完整接收者类型，可以用于返回已有的 self。它不提供构造器或静态成员；`Self { ... }`、`Self.origin()` 不能靠继承获得合法性。

封闭的数据分支用 `type` 内的显式 cases：

```spore
type Option[A: Type] {
    cases {
        case None;
        case Some { pub field value: A; }
    }
}

fn value_or[A: Type](option: Option[A], fallback: A) -> A {
    match option {
        Option[A].None {} => fallback,
        Option[A].Some { value: let value } => value
    }
}

static sample: Option[Int] = Option[Int].Some { value: 42 };
static recovered: Int = value_or[Int](sample, 0);
```

cases 不增加一层名字，因此写 `Option[Int].Some`。构造时必须选分支，不能写 `Option[Int] {}`。普通 `type Empty;` 是空记录类型；`type Never { cases {} }` 没有分支，是无值类型。

模式中新绑定必须逐处写 `let`，裸名字（包括 true、false）不隐式绑定。模式只能点名当前视图中此处可见的分支和独立 field，不能从父类型恢复隐藏子类型。要匹配派生值，先用点号选取它，如 `match p.sum { 42 => true, _ => false }`。

`if` 是两路条件。显式写 `if P = e` 时直接用 P 匹配 e。只写 `if e` 时，由 e 的静态类型补全匹配。带臂的 `match` 不使用这条默认匹配。

```spore
type ExitStatus {
    pub field code: Int;
    match ExitStatus { code: 0 };
}

fn succeeded(status: ExitStatus) -> Bool {
    if status { true } else { false }
}

type UserType { pub field score: Int; }
type Session { pub field user: UserType; }

fn can_access(s: Session) -> Bool { s.user.score > 0 }
fn authorize(s: Session, h: when (can_access(s))) -> Int { 1 }

fn access(s: Session) -> Int {
    if h: can_access(s) { authorize(s, h) } else { 0 }
}
```

`if status` 补成 `if ExitStatus { code: 0 } = status`，匹配的仍是 status。需要计算的判断直接写出名字，例如 `if can_access(s)`。这里用 `h` 记录本次检查的证据，`authorize` 的签名也写出了所需条件。若策略由调用者选择，可以传入 `allow: Session -> Bool`，然后测试 `allow(s)`。

标准库在 `Bool` 上声明 `match Bool.True {};`。同一模式用于整个归纳家族，因此即使主语的类型已细化为 `Bool.False`，条件也会失败。分支不能另选模式。普通子类型和记录投影不继承这项约定。见[默认匹配](semantics.md#s-default-match)。

## 4. 元组与函数参数组

```spore
fn add(left: Int, right: Int) -> Int { left + right }
fn sum_pair(pair: (: Int, : Int)) -> Int { add(pair.0, pair.1) }
fn ready() -> Unit { () }

static pair: (: Int, : Int) = (20, 22);
static singleton: (: Int,) = (42,);
static total: Int = sum_pair(pair);
```

| 写法 | 含义 |
| --- | --- |
| `(x)` | 分组，仍是 x |
| `(x,)` / `(: A,)` | 单元素元组值 / 类型，尾逗号不能省略 |
| `(x, y)` / `(: A, : B)` | 二元素元组值 / 类型 |
| `(A: Type, value: A)` | 后一个字段类型依赖前一个字段的元组类型 |
| `()` / `Unit` | 零元素元组值 / 内置类型 |
| `pair.0` / `pair.1` | 从零开始取元组字段 |
| `(A, B) -> C` | 两个普通参数的函数类型 |
| `(pair: (: A, : B)) -> C` | 一个元组参数的函数类型 |

`add(20, 22)` 与 `sum_pair((20, 22))` 使用不同的参数组。语言不自动拆包或柯里化；`ready()`、`f(())`、`f((x, y))` 也不同。写 `type EmptyRecord;` 会得到独立名义记录，`EmptyRecord {}` 不自动等于内置 `()`。教程不依赖未定义的 Tuple 类型别名。

### 同一个符号怎样用于不同类型

[标准库](stdlib/builtin.md#普通运算符)把加法的两个实现列在一个名字下，再把 `+` 指向它。

```spore
pub overload add { Int.add; Nat.plus; }
infixl:60 "+" = add;
```

这两个声明已经随标准库预加载。应用代码可以混用两种写法。

```spore
static one: Nat = Nat.Succ { previous: Nat.Zero {} };
static integer = add(1, 1);       # Int.add
static natural = add(one, one);  # Nat.plus
static ok = same(integer, 1 + 1);
static also_ok = same(natural, one + one);
```

无后缀整数属于 `Int`，`one` 属于 `Nat`。`add(one, 1)` 和 `one + 1` 都没有匹配项。要得到整数可以写 `Int.of_nat(one) + 1`。候选函数各自取名，`add`、`multiply` 和 `same` 也只是[普通的库声明](conformance/cases/dynamic/ok/overload-arithmetic.sp)。要让符号跟随自定义的同名集合，还须在当前作用域登记这个符号。

### 怎样把重载调用传给回调

[`os.open_dir`](stdlib/os.md#目录访问) 同时接受路径和字符串。直接传 `os.open_dir` 时没有实参来选定函数。把调用包在 lambda 里，`and_then` 先给 `text` 确定类型 `Str`，再检查 `os.open_dir(fs, text)`。

```spore
import os;

fn configured(fs: os.FileRead, result: os.Result[Str]) ~> os.Result[os.Directory] {
    result.and_then(text => os.open_dir(fs, text))
}
```

若已有 `os.Result[os.Path]`，同样可以写 `path => os.Directory.open(fs, path)` 传给 `and_then`。即使写明函数类型，也不能把整个重载集赋给变量。

### 泛型代码怎样指定比较方式

泛型函数可以把比较方式交给调用者。下面的 `Eq` 是示例自己声明的记录。函数体内把 `==` 绑定到传入的字段，退出函数后继续使用标准库登记。

```spore
type@<u> Eq[A: Type@<u>] {
    pub field test: (A, A) -> Bool;
}

fn@<u> contains[A: Type@<u>](xs: List[A], target: A, eq: Eq[A]) -> Bool {
    infix:50 "==" = eq.test;
    match xs {
        List[A].Empty {} => false,
        List[A].Item { value: let x, rest: let tail } =>
            if x == target { true } else { contains(tail, target, eq) }
    }
}

fn same_parity(x: Int, y: Int) -> Bool { x % 2 == y % 2 }
static exact = Eq[Int] { test: Int.same };
static parity = Eq[Int] { test: same_parity };
static missing = contains([1, 4], 2, exact);  # false
static found = contains([1, 4], 2, parity);   # true
```

`x == target` 展开为 `eq.test(x, target)`。列表里没有 2，但 4 和 2 都是偶数。也可以从同一层作用域传入字符串比较器。[完整案例](conformance/cases/dynamic/ok/operator-contains.sp)还覆盖空列表和作用域外的比较。

### 除数可能是零时怎样写

整数除法和取余都需要非零除数。已知非零的整数可以直接传入。若输入是任意整数，先检查，再在零分支给出结果。

```spore
fn quotient(x: Int, y: Int.NonZero) -> Int { x / y }

fn divide_or(x: Int, y: Int, fallback: Int) -> Int {
    if Int.is_nonzero(y) { quotient(x, y) } else { fallback }
}

static result = divide_or(7, 0, 42);
```

成功分支提供 y 非零的证据。这里的调用走另一分支，得到 42。直接写 `1 / 0` 或在检查前写 `x / y` 都会被[静态拒绝](semantics.md#s-integer-division)。

### 调用时推断的值是否需要传递

```spore
type Tagged[b: Bool] { pub field value: Bool; }

fn payload[b: Bool](x: Tagged[b]) -> Bool { x.value }
fn index[b: Bool](x: Tagged[b]) -> Bool { b }

fn demo(flag: Bool) -> Bool {
    let t = Tagged[flag] { value: false };
    index(t)
}

static yes: Bool = demo(true);
static no: Bool = demo(false);
```

在 `demo` 里，t 的类型告诉检查器应把 flag 补给 b。检查器知道要补哪个变量，即使运行时才知道它的布尔值。把 `index(t)` 换成 `payload(t)`，两次调用就都返回 false。

| 已知调用目标 | 需要 b | 需要 x |
| --- | --- | --- |
| `payload` | 否 | 是，读取 value |
| `index` | 是，返回 b | 否 |

两者的源码函数类型相同。编译器可对直接调用分别省去 b 或 x。这里构造 t 也可一起省去。若 t 的字段初值发出请求，就必须保留请求。见[隐式擦除](semantics.md#s-erasure)和[求值规则](semantics.md#d-erasure)。

### 怎样让回调和精化记录也能省去证据

```spore
axiom static assumed: (1 ~= 1);
fn known(x: Int, erased h: 1 ~= 1) -> Int { x }
fn via(f: (x: Int, erased h: 1 ~= 1) -> Int) -> Int { f(42, assumed) }
fn safe_div(x: Int, y: Int, erased ok: when (Int.is_nonzero(y))) -> Int { x / y }
static answer = via(known);
```

检查 via 时只知道 f 的类型。它的第二个参数有 [`erased` 承诺](semantics.md#s-erased-parameter)，所以可以在逻辑项中传入 assumed，无须在运行时取得公设的值。结果是 42。若把 known 改成读取 h 的实现，定义本身就会被拒绝。若只去掉 known 的标记，即使函数体仍然只返回 x，传给 via 时也会因签名不匹配而被拒绝。记录字段同样支持 `erased field`；标准库 `Refined` 的 `valid` 声明为 `pub erased field`，因此 `safe_div` 可以把擦除的 `ok` 直接填入 `Int.NonZero` 并用于 `x / y`，同时在独立编译下也省去证明载荷。

### 纯函数、运行时计算与纯度多态

```spore
fn inc(x: Int) -> Int { x + 1 }

fn bump(counter: Ref[Int]) ~> Int {
    let next = Ref.get(counter) + 1;
    Ref.set(counter, next);
    next
}

fn apply[p: Purity](f: () -[p]-> Int) -[p]-> Int { f() }

fn compose[p: Purity, q: Purity](
    f: Int -[p]-> Int,
    g: Int -[q]-> Int,
) -> (Int -[p \/ q]-> Int) {
    x => g(f(x))
}

static pure_answer: Int = apply(() => inc(41));

fn run() ~> Int {
    let counter = Ref.new(40);
    let step = compose(inc, _ => bump(counter));
    apply(() => step(0))
}
```

`->` 表示纯且可证终止的数学函数，可安全进入类型、精化条件与证明。`~>` 表示运行时计算，允许使用 `Ref`、宿主能力与一般递归，但不能在纯函数或类型中被调用。`apply` 用静态类别 `[p: Purity]` 连接回调与自身纯度：`pure_answer` 推断 `p = Pure`，结果仍是纯的；`run` 中 `compose` 用 `p \/ q` 合并纯度，得到运行时箭头 `Int ~> Int`。见[纯度规则](semantics.md#s-purity)。

### 宿主能力按普通记录传递

```spore
import os;

fn open_default(fs: os.FileRead) ~> os.Result[os.Directory] {
    os.current_dir(fs).and_then(base => os.open_dir(fs, base))
}
```

[最终程序选择一个平台](semantics.md#s-platform)。例如命令行程序在应用模块写 `import cli;`，在私有的 `main(args)` 里直接调用 `cli.print(text)`。平台用普通的纯函数 `connect(app: App) -> Exports` 将入口封装成宿主可调用的记录。宿主调用导出的 `run` 时才读取命令行参数、执行应用并解释退出结果。含多个回调的应用也可提供记录，见[连接案例](conformance/cases/dynamic/ok/platform-connect.sp)。

平台公开模块内部可调用本实例的私有宿主操作。同一实例内要把不同请求写进不同日志，可以把具体写出函数传给调用者。文件系统操作也可以通过普通能力记录（如 `os.FileRead`）传入运行时函数。`os.Result.and_then` 使用 `[p: Purity]`，同一份方法既能串接纯转换，也能串接 `os.open_dir` 这样的运行时调用。测试时直接构造内存中的 `os.FileRead` 记录即可替换宿主实现，不依赖动态处理器。

### 用纯 `Task`、结构化清理与 `Machine` 组织异步程序

```spore
import task;

type AppReq {
    cases {
        case Fetch { pub field url: Str; }
        case Open { pub field path: Str; }
        case Read { pub field fd: Int; }
        case Close { pub field fd: Int; }
        case Sleep { pub field ms: Int; }
    }
}

fn AppReply(req: AppReq) -> Type {
    match req {
        AppReq.Fetch { ... } => Str,
        AppReq.Open { ... } => Int,
        AppReq.Read { ... } => Str,
        AppReq.Close { ... } => Unit,
        AppReq.Sleep { ... } => Unit,
    }
}

fn fetch(url: Str) -> task.Task[AppReq, AppReply, Str] {
    task.Task.request[AppReq, AppReply](AppReq.Fetch { url: url })
}

fn read_scoped(path: Str) -> task.Task[AppReq, AppReply, Str] {
    task.Task.with_resource[AppReq, AppReply, Str](
        AppReq.Open { path: path },
        fd => task.Task.request[AppReq, AppReply](AppReq.Read { fd: fd }),
        fd => task.Cleanup.request[AppReq, AppReply](AppReq.Close { fd: fd }),
    )
}

fn load_pair(url: Str, path: Str) -> task.Task[AppReq, AppReply, (: Str, : Str)] {
    task {
        let remote = await fetch(url);
        let local = await read_scoped(path);
        (remote, local)
    }
}

static worker: task.Machine[Int, Str, task.Task[AppReq, AppReply, Unit]] =
    task.Machine[Int, Str, task.Task[AppReq, AppReply, Unit]] {
        initial: 0,
        update: (count, url) => (
            count + 1,
            [task.Task.map[AppReq, AppReply, Str, Unit](fetch(url), _ => ())],
        ),
    };

fn main(driver: task.Driver[AppReq, AppReply]) ~> (: Str, : Str) {
    task.run[AppReq, AppReply, (: Str, : Str)](driver, load_pair("https://example", "/etc/hosts"))
}
```

`task { ... }` 与前缀 `await` 仅是展开为 `task.Task.bind`／`task.Task.done` 的纯语法糖：`load_pair` 与 `read_scoped` 都是纯函数 `->`。`Task.with_resource` 把原子获取、使用体与不可中断 `Cleanup` 绑定在同一个 `Bracket` 节点中，即使被外层 `Task.race` 取消也不会遗漏 `Close`。平台在等待时可以处理其他事件，再唤醒[共用执行器](semantics.md#d-platform)。清理期间同一任务树的其他应答先暂存。无界循环则放在 `task.Machine`（纯状态转移）与 `task.run_machine`（`~>` 驱动）中。详见 [task 模块](stdlib/task.md)与[任务规则](semantics.md#s-task)。

## 5. 参数的类别与推断

| 类别 | 声明或绑定 | 使用 | 放的内容 |
| --- | --- | --- | --- |
| 宇宙层级 | `fn@<u> f` | `f@<u>` | 层级大小，不是普通整数值 |
| 纯度 | `[p: Purity]` | `-[p]->`、`->`、`~>` | 二值静态纯度标记（`Pure`／`Runtime`），无层级 |
| 普通类型／项参数 | `[A: Type@<u>, n: Nat]`、`(x: A)` | `f[A, n](x)` | 类型、值索引、普通输入 |
| 结构维度 | `@i => body` | `p@i`、`p@(i, j)` | 维度名字与端点 |

`[]` 绑定隐式参数，允许省略实参并请求推断。`()` 绑定显式参数，调用者须提供实参。两组都能传类型和值。

```spore
fn choose[flag: Bool](x: Int, y: Int) -> Int {
    if flag { x } else { y }
}
fn empty[A: Type]() -> List[A] { [] }

static one = choose[true](1, 2);
static xs: List[Int] = empty();
static ys = empty[Int]();
```

两个整数和结果类型都不能告诉我们该选哪一个。`choose` 的声明会在 `flag` 处收到警告，`choose[true](1, 2)` 合法，`choose(1, 2)` 会报错。如果希望每次调用都显式选择，可以把 `flag: Bool` 放到 `()` 中。`empty` 则能从期望的 `List[Int]` 推断元素类型。去掉期望类型后，`static ys = empty();` 仍须补传 `Int`。

再看两个签名相同的类型族。

```spore
static F: [X: Type] -> Type = [X] => List[X];
static K: [X: Type] -> Type = [X] => Int;
fn keep(xs: List[Int]) -> List[Int] {
    let ys: F[_] = xs;
    ys
}
static one: K[Bool] = 1;
```

`F[_]` 展开后是 `List[_]`，从 `xs` 的类型可以读出 `X = Int`。`K[_]` 展开后只剩 `Int`，因此 `K` 的声明会收到警告，使用时写 `K[Bool]` 就能确定 X。只有 `[X: Type] -> Type` 这个签名时，检查器还不能判断 X 是否会保留，暂不警告。见[声明规则](semantics.md#s-implicit-parameter)与[调用规则](semantics.md#s-generic-inference)。

类型宇宙 `Type@<u>` 使用层级表达式，省略时推断。命题与数据同属 `Type`。层级可用 `u + 1` 取后继、`u \/ v` 合层。下文实验演算的 `Type<0>` 是其独立输入格式，不能直接视作当前源码宇宙。

维度只属于结构环境，不能写成普通 `let i = ...` 的值，也不能传给 `f(i)` 或 `f[i]`。路径本身则是普通值，可以存入字段、返回或绑定。

## 6. 归属、子类型、相等分别在说什么

每个完成展开的项有唯一的[主类型](semantics.md#s-principal-type)。类型项的主类型是宇宙。`Child <: Parent` 则描述子类型关系，允许把 Child 的实例按 Parent 使用。

```spore
type Named { pub field name: Str; }
type HasId { pub field id: Int; }
type User: Type@<0> where User <: HasId {
    pub static label: Named = Named { name: "User" };
}

User.label: Named;
static metadata: Named = User.label;
static identified: HasId = User { id: 42 };
```

这里 `User` 是类型，`User.label` 是具名的结构值，`User { id: 42 }` 是实例。`User.label: Named;` 只检查已有的值。直接写 `type User: Named` 会被拒绝，提供同名的 `static name` 也无法改变 User 的类型。多个约束可以放在 [`where` 列表](syntax.md#g-relations)中。

同一个类型可以提供多种运算。下面用整数演示加法与乘法的选择，为突出用法省略了代数定律的证明字段。

```spore
type Monoid {
    pub field carrier: Type@<0>;
    pub field unit: carrier;
    pub field op: (carrier, carrier) -> carrier;
    as type = carrier;
    as fn = op;
}

type Arithmetic {
    pub static additive: Monoid = Monoid {
        carrier: Int, unit: 0, op: (x, y) => x + y
    };
    pub static multiplicative: Monoid = Monoid {
        carrier: Int, unit: 1, op: (x, y) => x * y
    };
}

fn combine(m: Monoid, x: m, y: m) -> m {
    m(x, y)
}
static sum: Int = combine(Arithmetic.additive, 6, 7);
static product: Int = combine(Arithmetic.multiplicative, 6, 7);

type Element[m: Monoid] { pub field value: m; }
fn combine_elements[m: Monoid](x: Element[m], y: Element[m]) -> m {
    m(x.value, y.value)
}
static six: Element[Arithmetic.additive] = Element[Arithmetic.additive] { value: 6 };
static seven: Element[Arithmetic.additive] = Element[Arithmetic.additive] { value: 7 };
static indexed_sum: Int = combine_elements(six, seven);
```

`-> m` 是返回类型，后面的 `{ m(x, y) }` 是函数体。按 `as type` 展开，`x`、`y` 和返回值的类型都是 `m.carrier`。函数体最后一个表达式 `m(x, y)` 按 `as fn` 展开为 `m.op(x, y)`，它的值就是返回值。

两次调用 `combine` 时，`x`、`y` 和结果的类型都是 `Int`。给定 6 和 7，加法得到 13，乘法得到 42。仅凭 `Int` 无法决定用哪份运算，所以 `m` 要显式传入。如果把签名改成 `combine[m: Monoid](x: m, y: m) -> m`，声明处会警告。此时 `combine[Arithmetic.additive](6, 7)` 合法，`combine(6, 7)` 会在调用处报错。

`combine_elements` 则能从 `Element[Arithmetic.additive]` 的索引确定 `m`。这里 `indexed_sum` 为 13。两个实参的索引必须一致，不能[混用两份结构](conformance/cases/static/reject/inconsistent-structure-indices.sp)。自定义自然数的完整例子见 [Nat 上的加法和乘法](conformance/cases/dynamic/ok/named-monoids.sp)。

字段的类型已经写明，两个解释都可以省略结果注解。需要约束层级或为 lambda 指定参数类型时，也可以写成下面这样。

```spore
type Increment {
    as type: Type@<0> = Int;
    as fn: Int -> Int = x => x + 1;
}

fn twice(d: Increment, x: d) -> d { d(d(x)) }
static result: Int = twice(Increment {}, 40);
```

`twice` 的 `d` 也要显式传入。`x: d` 展开成 `x: Int`，签名里没有保留 `d` 的索引。

普通值传递保留原结构。`let n = m;` 得到的仍是 Monoid。把运算传给高阶函数时要写 `m.op`。解释只在声明指定的位置展开一步，详见[解释选择](semantics.md#s-interpretation)。

源码中与相等相关的写法如下。

| 写法 | 结果或角色 |
| --- | --- |
| `static x = e;` | 建立定义 |
| `x ~= y` | `builtin.Id[A, x, y]`，证据用于依赖替换 |
| `x ~~ y` | `builtin.Path[A, x, y]`，可取维度上的值 |
| `x == y` | 普通中缀运算符（预设优先级 50、非结合），可按作用域重定义 |

比较类型决定可观察的 field。父视图相等不推出更精细子类型中的相等。两个结构使用相同的载体也不意味着它们的运算相等。`property` 和 `method` 不独立参与对象相等。转换后若目标视图将它们作为 field，就要在该视图比较相应的值。证明与路径同属于 `Type@<u>`。同一对端点的两条同一性证明或两条路径都不自动定义相等；分别在给出 `builtin.UniqueId` 或 `builtin.UniquePath` 证据时，通过 `builtin.squash` 或 `builtin.path_squash` 构造高阶证据。

`field p: () -> P;` 是实例须提供的证据函数要求，`field p: P;` 是证据值要求。`axiom static p: P;` 直接引入假设，`fn p() -> P { proof }` 给出证明。例如 [`funext`](stdlib/builtin.md#同一证明路径与函数外延性) 是有证明体的定理。它用 `id_to_path` 把逐点同一证明转换为路径，用 `function_path_from_pointwise` 得到函数路径，再用 `path_to_id` 得到函数的同一证明。

精化类型把基础值和证据放在一起。普通记录也能单独选择怎样使用这些字段。

```spore
type Octet {
    pub field raw: Int;
    pub erased field in_range: when (raw >= 0, raw < 256);
    refines raw;
}

fn read(b: Octet) -> Int { b }
fn classify(b: Octet) -> Bool { match b { 47 => true, _ => false } }
static slash: Octet = 47;
```

`refines raw;` 让 `read` 返回 `b.raw`，也让 `classify` 直接匹配整数。`slash` 的目标是 `Octet`，所以检查器把 `47` 填入 `raw`，为 `in_range` 补上 `()`。换成 `256` 就不能构造。其余独立字段都须是擦除见证；自动引入不用字段默认值。两份不同的同级证据都能填同一个洞时，须显式指定要存入的证据。见[构造与证据](semantics.md#s-refinement-intro)。

改成 `as super = raw;` 后，`read` 和 `classify` 仍然成立，`slash` 则要写成 `Octet { raw: 47, in_range: () }`。这种投影允许保留其他数据。例如[带时间戳的读数](conformance/cases/dynamic/ok/record-reading.sp)可以按整数比较，泛型函数仍返回完整读数。单凭整数不能恢复时间戳。

如果 `UserId` 和 `OrderId` 都把正整数声明为基础类型并允许精化引入，就能从一个投影出正整数，再构造另一个。需要区分身份时，用不声明投影的普通记录包装精化值。只想从整数创建记录时，显式写出单位或调用具名函数，例如用 [`Seconds.from`](conformance/cases/static/accept/record-explicit-construction.sp) 指定秒，或用 [`decimal`](conformance/cases/dynamic/ok/record-projections.sp) 选择十进制。

标准库用 `refines value;` 选取 `Refined` 的基础字段。`when` 与 `if` 共用元组的短路匹配规则。下面的 `byte_range(self)` 返回 `Bool`，所以它采用 `Bool` 声明的成功模式。`Slash` 直接指定要匹配的整数。

```spore
fn byte_range(x: Int) -> Bool {
    if (x >= 0, x < 256) { true } else { false }
}
static Byte = Int when byte_range(self);
static Slash = Byte when (47 = self);

fn byte_or_zero(x: Int) -> Byte {
    if (x >= 0, x < 256) { x } else { 0 }
}
fn pack(x: Int, lower: when (x >= 0), upper: when (x < 256)) -> Byte { x }
fn is_slash(b: Byte) -> Bool {
    match b { 47 => true, _ => false }
}
```

在成功分支里，x 的类型仍是 `Int`。返回位置期望 `Byte`，两份比较成功的证据可按 `byte_range` 的定义组合。调用 `pack` 时同样可以把证据作为参数传入。失败分支的 `0` 本身就能通过范围检查。在期望 `Int` 的位置使用已有的 `Byte` 会投影其 `.value`。

比较 `x >= 0` 返回 `Bool`。`lower: when (x >= 0)` 接收该比较成功的证据。`Int when (self >= 0, self < 256)` 把整数和整组证据放进一个记录，条件里的 `self` 指向该整数。元组模式中的 `let` 对后续分量可见，例如匹配出 `Option.Some` 的字段后再检查其值。

下面的程序在除数为零时跳过求余。把两个表达式先存入普通元组会在构造时就尝试求余，此时尚无非零证据。后一个函数使用精化保存的证据，使单臂解构覆盖全部输入。

```spore
fn divides(n: Int, d: Int) -> Bool {
    if (Int.is_nonzero(d), n % d == 0) { true } else { false }
}

static Both = (: Bool, : Bool) when self;
fn unpack(x: Both) -> Int {
    let (Bool.True {}, Bool.True {}) = x;
    1
}
```

如果要返回自增后的字节，原有的 `x.value < 256` 允许 x 等于 255。先做一次更严格的检查，再把上下界都向前推一步。

```spore
import os;

fn inc(x: os.Byte, h: when (x.value < 255)) -> os.Byte {
    let lo = Int.succ_nonneg(x.value, _);
    let hi = Int.succ_lt_succ(x.value, 255, h);
    x.value + 1
}

fn inc_sat(x: os.Byte) -> os.Byte {
    if h: x.value < 255 { inc(x, h) } else { x }
}
```

`_` 从 `x.valid` 取得原值非负的证据。第二个引理将 `x.value < 255` 变成 `x.value + 1 < 255 + 1`，右边计算为 256。返回处用 lo 和 hi 补齐 `os.Byte` 的证据字段。输入 254 和 255 都返回 255，后者直接保留 x。可对照[显式构造](conformance/cases/static/accept/byte-successor-explicit.sp)和[自动构造](conformance/cases/dynamic/ok/byte-successor.sp)。

下面的 `span` 在成功分支得到 `lo <= hi` 的证据，可以直接传给 `require_ordered`。

```spore
fn require_ordered(lo: Int, hi: Int, ok: when (lo <= hi)) -> Int { hi - lo }
fn span(lo: Int, hi: Int) -> Int {
    if h: lo <= hi { require_ordered(lo, hi, h) } else { 0 }
}
```

条件须纯且可证明终止。证据类型在成功时归约为 `Unit`，失败时归约为 `Empty`。这个区别也能帮助检查下面的 `head`。

```spore
type List[A: Type] {
    cases {
        case End;
        case Item { pub field value: A; pub field rest: List[A]; }
    }
}
static NonEmpty = List[Int] when (List[Int].Item { ... } = self);
fn head(xs: NonEmpty) -> Int {
    match xs { List[Int].Item { value: let x, rest: _ } => x }
}
```

假设 `xs.value` 是 `End`，它的 `xs.valid` 就必须有类型 `Empty`。虽然 `valid` 是擦除字段，仍可在不可达缺口通过零分支空类型消去排除这一情形。需要携带其他擦除证据时直接写 `Refined[A, P]`，其中 `P: A -> Type@<v>`；需要运行时可读的依赖数据时，使用依赖元组或不含 `erased` 的普通记录。详见[精化与覆盖](semantics.md#s-refinement-coverage)。

## 7. 立方路径与边界

```spore
static constant: (7 ~~ 7) = Path.refl(7);
static proof: (7 ~= 7) = path_to_id(constant);

fn@<u> endpoint[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> A {
    p@1
}
```

预加载的 `Path[A, a, b]` 按定义展开为 `@i -> A@[i = 0 => a, i = 1 => b]`。沿维度 i 取到的项属于 A，端点 0 必须是 a，端点 1 必须是 b。`@i ->` 定义维度类型，`@i =>` 构造维度函数，`p@i` 取它在 i 的投射。维度表达式只有 0、1 和维度名字。反转路径可用 [`path_symm`](stdlib/builtin.md#立方路径与-kan-契约)，它通过 `path_transport` 实现。

`@<0>` 是层级实参，`@0` 是维度端点。`@[...]` 属于同一个维度类型 binder，正确分组是 `(@i -> A@[...])`；`(@i -> A)@[...]` 和 `Alias@[...]` 都不合法。

边界条件只引用当前类型绑定的维度；边界右侧可以引用外层维度。多条边界同时成立，在重叠面上必须定义相等，顺序没有优先级。相容边界并不保证能构造填充项。

二维值写 `@(i, j) => body`，应用写 `sq@(r, s)`；`sq@r` 消耗前缀并返回剩余维度的函数。部分应用只推断对已消耗形式维度稳定的边界，不能因输入碰巧是 0 就随意强化类型。表面面条件只有端点等式。图式见[维度规范](dimensions.md)。

验证工具检查这些源码的语法。各个类型构造上的 `coe`、`hcom` 与 `fhcom` 计算规则仍需逐项给出并[核验](proof-goals.md#结构维度的后续验证)。

## 8. 从程序切换到演算

演算明确写出“在什么前提下，判断什么”。最常用的一行是：

```text
Γ ⊢ t: A
```

读作“在上下文 Γ 下，项 t 具有类型 A”。Γ 是按顺序列出的名字与类型，例如 `A: Type<0>, a: A`；`⊢` 叫判断符。它不属于 Spore 程序的源码文法。

| 演算记号 | 读法 |
| --- | --- |
| `Π(x: A). B` | 依赖函数类型，结果类型 B 可以使用输入 x |
| `λ(x: A). t` | 接收 x 的函数，体为 t |
| `Σ(x: A). B` | 依赖数据对，第二项类型可以使用第一项 |
| `t ≡ u: A` | 在共同承载类型 A 下定义相等 |
| `t ↦ u` | 一步计算得到 u |
| `B[a/x]` | 把 B 中自由的 x 换为 a，避免变量被错误捕获 |
| `e ⇒ A` / `e ⇐ A` | 合成 e 的类型 / 按已知期望 A 检查 e |

Π 的“依赖”体现在结果类型可以提到输入；普通 `A -> B` 是 B 不依赖输入的特例。Σ 的两个分量分别用 `fst`、`snd` 取出；源码元组在当前演算中展开为以 Unit 结束的 Σ 链，不能把原始二元 Σ 与任意元组直接混同。

一条应用规则读法如下：

```text
Γ ⊢ f: Π(x: A). B       Γ ⊢ a: A
───────────────────────────────── Π-E
Γ ⊢ f(a): B[a/x]
```

横线上是前提，下面是结论，右侧是规则名。先知道 f 的类型，再检查实参 a，结果类型就是把 a 代入 B。类型检查不是比较字符串；绑定重命名、代入和上下文都参与解释。

## 9. 实际运行一份演算实验

在相邻的 spore-lab checkout 根目录：

```sh
uv sync --frozen
uv run --frozen spore-lab calculus defeq --case tutorial-identity
```

这个内置案例与下面的完整 JSON 相同。也可以把 JSON 保存为 identity.json，再运行 `uv run --frozen spore-lab calculus defeq identity.json`。网页里选择“规范化与定义等价”，导入同一实验文件即可。相邻 `spore-lab` 仓库的 `README.md` 给出工作台启动命令。

```json
{
  "format": "spore-lab/experiment/2",
  "kind": "normalize",
  "name": "入门：恒等函数的计算",
  "calculus": {
    "rules": "spore-calculus/type/1",
    "features": {
      "data": false,
      "eta": false,
      "universe_polymorphism": false,
      "nominal_records": false
    }
  },
  "context": "axiom A: Type<0>\naxiom a: A\nstatic id: A -> A = x => x",
  "left": "id(a)",
  "right": "a",
  "type": "A",
  "max_steps": 50000
}
```

JSON 的 `context` 使用该版本 Lab 演算专用的输入格式。源码中对应的公设写作 `axiom static A: Type@<0>;` 和 `axiom static a: A;`。上面的三行分别声明一个类型 A、一个值 a、一个透明恒等函数 id。这里 axiom 明确表示实验前提，并没有凭空证明 A 有元素。实验会先检查上下文和两端类型，再展开 id 并应用函数，得到 `status: "equal"`、`rechecked: true` 和共同核心 certificate。

运算名称与实际发生的事：

| 规则 | 例子 | 意思 |
| --- | --- | --- |
| β | `(λ(x: A). x)(a) ↦ a` | 应用函数，代入实参 |
| δ | `id(a) ↦ (λ(x: A). x)(a)` | 展开已检查的透明定义 |
| ζ | `let x = a; x ↦ a` | 消去局部定义 |
| Π-η | `f ≡ λ(x: A). f(x): A -> B` | 在 x 新鲜且两端有类型时比较函数；需要 eta 开关 |
| Σ / 元组 η | `p ≡ (p.0, p.1)` | 在同一个二元组类型下保留所有字段；需要 data 和 eta |

`Type<0>: Type<1>`，并且 `a: Type<0>` 不自动得到 `a: Type<1>`。共同 Type 演算的 Type 层级是自身的 Sort 编码，不能直接拿这个 JSON 当作完整源语言宇宙的证明。

四个开关分别拥有清楚的范围：data 启用 Σ/Unit/元组，eta 启用相应有类型 η，universe_polymorphism 启用符号层级与显式实例化，nominal_records 启用有限名义记录。记录依赖 data；当前支持满足依赖的 12 个组合。所有四个开关都须明确给出。编码中的 `/2` 或 `/3` 表示文件结构版本，不表示按 v1/v2 划分语言内核。

## 10. 再做三个实验

```sh
uv run --frozen spore-lab calculus defeq --case tutorial-tuple
uv run --frozen spore-lab calculus defeq --case eta-disabled
uv run --frozen spore-lab calculus elaborate --case tutorial-hole
```

1. **tutorial-tuple**：上下文是 `axiom p: (A: Type<0>, : A)`，比较 p 与 `(p.0, p.1)`，开启 data/eta 后得到 equal。第一个字段本身是类型，第二个字段的类型取决于它。
2. **eta-disabled**：比较 f 与 `λ(x: A). f(x)`，关闭 eta 后得到 not_equal。把 eta 改为 true 后得到 equal；这说明规则选择会影响定义相等。not_equal 不等于得到 `f ~= g` 的否定证明。
3. **tutorial-hole**：上下文只有 `axiom A: Type<0>`，输入 `?value`，期望类型 A，得到 pending。知道一个洞的类型，并不意味着已经找到了它的值；未解洞不会成为公设或成功证书。

精化工作台接收表面项与可选期望类型，把省略的信息变成约束。例如期望 `A -> A` 可以指导 `x => x` 的参数类型。要观察类型洞的求解，另用下面这份上下文；poly_id 显式接收类型参数，与前面的单态 id 不同：

```text
axiom A: Type<0>
axiom a: A
static poly_id: Π[X: Type<0>]. X -> X = λ[X: Type<0>]. λ(x: X). x
```

输入 `poly_id[_](a)`、期望类型 A，会从 a 的类型把洞解为 A，得到 elaborated 与 rechecked。完整案例可以运行：

```sh
uv run --frozen spore-lab calculus elaborate --case tutorial-inference
```

演算中的方括号应用是显式应用形式，当前录入器不会因为省略 `[]` 自动插入源语言的隐式参数。

原子判断工作台另有有限闭包规则，输入如 `x: A`、`A <: B`，可以推出 `x: B`。这里的用户前提是明确假设，不能当作已通过完整语言类型检查的事实。它使用自己的原子实验格式；data/eta 等开关不适用。

| 结果 | 应该怎样理解 |
| --- | --- |
| equal / elaborated / checked | 对应入口在所列规则与前提下成功；查看具体产物及 assumptions |
| not_equal | 该配置下不定义相等，不是路径不等的证明 |
| pending | 仍有洞或约束 |
| unsupported | 构造不在该实现的支持范围 |
| invalid | 输入格式、作用域或已支持的类型规则不成立 |
| undetermined | 预算等限制使检查未完成 |
| 原子 complete / not_derivable | 有限闭包已完成 / 目标不在该闭包内，不是全理论的不可证结论 |

## 11. 继续阅读

- 查语法拼写用[语法速览](quick-reference.md)，查类型和求值规则用[规范入口](README.md)。
- 在 Spec 根目录运行 `uv run --frozen spore-spec check` 可检查本导览的完整源码块。实现的类型、求值与证明观察见[符合性套件指南](conformance/README.md)。
- 在相邻 Lab 根目录运行 `just guide-check` 可重放本导览的五个实验，`just common-check` 可复核共享证书。更多实验及其运行命令见该仓库的 `examples/README.md`。
