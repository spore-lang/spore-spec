## 默认预加载的基础类型、依赖归纳器和同一类型。程序中的 `a ~= b` 使用本模块的 `Id`。

## 零元组的类型，唯一的值写作 `()`。
@doc.group("基础类型")
pub type Unit {
    ## 对单元值作依赖归纳，返回为 `()` 给定的基例。
    @doc.example("builtin-mltt-computation#from_unit")
    pub fn@<v> inductor(C: Unit -> Type@<v>, at_unit: C(()), x: Unit) -> C(x) {
        at_unit
    }
}

## 没有构造子的类型。对其证据作空匹配可以得到任意目标类型的项。
@doc.group("基础类型")
pub type Empty {
    cases {}

    ## 从 `x: Empty` 消去到 `C(x)`，无需提供任何构造分支。
    @doc.example("builtin-mltt")
    pub fn@<v> inductor(C: Empty -> Type@<v>, x: Empty) -> C(x) {
        match x {}
    }
}

## 把基础值与该值满足类型族 `P` 的证据保存在一起。
@doc.group("基础类型")
pub type@<u, v> Refined[A: Type@<u>, P: A -> Type@<v>] {
    ## 取出精化记录的基础值，也是向基础类型投影时返回的值。
    pub field value: A;
    ## 所存基础值的证据，类型为 `P(value)`。
    pub field valid: P(value);
}

## 保存左、右两种值之一。分支决定所携带值的类型。
@doc.group("基础类型")
pub type@<u, v> Either[A: Type@<u>, B: Type@<v>] {
    cases {
        ## 选择左分支，携带一个 A 的值。
        pub case Left {
            ## 取出左分支携带的 A 值。
            pub field value: A;
        }
        ## 选择右分支，携带一个 B 的值。
        pub case Right {
            ## 取出右分支携带的 B 值。
            pub field value: B;
        }
    }

    ## 根据和类型的分支调用 `at_left` 或 `at_right`，将该分支携带的值传给它。
    @doc.example("builtin-mltt-computation#from_left")
    @doc.example("builtin-mltt-computation#from_right")
    pub fn@<i, j, w> inductor[X: Type@<i>, Y: Type@<j>](
        C: Either[X, Y] -> Type@<w>,
        at_left: (x: X) -> C(Either[X, Y].Left { value: x }),
        at_right: (y: Y) -> C(Either[X, Y].Right { value: y }),
        s: Either[X, Y]
    ) -> C(s) {
        match s {
            Either[X, Y].Left { value: let x } => at_left(x),
            Either[X, Y].Right { value: let y } => at_right(y)
        }
    }
}

## 具有真、假两个分支的类型。用作条件时，默认匹配 `Bool.True {}`。
@doc.group("基础类型")
pub type Bool {
    cases {
        ## 构造假的布尔值。
        pub case False;
        ## 构造真的布尔值，布尔条件在这一分支成功。
        pub case True;
    }
    match Bool.True {};

    ## 对 `false` 返回 `at_false`，对 `true` 返回 `at_true`。结果类型可依赖输入的布尔值。
    @doc.example("builtin-mltt-computation#from_false")
    @doc.example("builtin-mltt-computation#from_true")
    pub fn@<v> inductor(C: Bool -> Type@<v>, at_false: C(false), at_true: C(true), b: Bool) -> C(b) {
        match b { Bool.False {} => at_false, Bool.True {} => at_true }
    }
}
## `Bool.False {}` 的预加载值。
@doc.group("基础类型")
pub static false: Bool = Bool.False {};
## `Bool.True {}` 的预加载值。
@doc.group("基础类型")
pub static true: Bool = Bool.True {};

## 由零和后继生成的自然数。
@doc.group("归纳数据")
pub type Nat {
    cases {
        ## 自然数零，是自然数归纳的起点。
        pub case Zero;
        ## 从前驱构造下一个自然数。
        pub case Succ {
            ## 该后继的前驱，归纳步骤的假设建立在这个数上。
            pub field previous: Nat;
        }
    }

    ## 在零处返回 `zero`，在后继处把前驱及其归纳结果传给 `step`。
    ##
    ## 在 `step(k, ih)` 中，`k` 是前驱，`ih` 的类型为 `C(k)`。
    ## 例如从 2 起步，每遇到一个后继就加 3，输入两个后继会得到 8。
    @doc.example("builtin-mltt-computation#from_nat")
    pub fn@<v> inductor(
        C: Nat -> Type@<v>, zero: C(Nat.Zero {}),
        step: (n: Nat, ih: C(n)) -> C(Nat.Succ { previous: n }), n: Nat
    ) -> C(n) {
        match n {
            Nat.Zero {} => zero,
            Nat.Succ { previous: let k } => step(k, Nat.inductor(C, zero, step, k))
        }
    }
}

## 同一元素类型的有限列表。列表字面量构造此类型。
@doc.group("归纳数据")
@doc.example("list-literal-values#words")
@doc.example("list-literal-unconstrained")
pub type@<u> List[A: Type@<u>] {
    cases {
        ## 构造没有元素的列表。
        pub case Empty;
        ## 在已有列表的开头添加一个元素。
        pub case Item {
            ## 列表的首元素。
            pub field value: A;
            ## 去掉首元素后的尾部列表。
            pub field rest: List[A];
        }
    }

    ## 对空表返回 `empty`，对非空表将首元素、原尾部和尾部的归纳结果传给 `item`。
    ##
    ## `tail` 是剩余列表，`ih` 是对它递归得到的结果。只需要折叠时，可以忽略 `tail`。
    ## 例如，计算长度时只要在每步给递归结果加一。
    ##
    ## ```spore
    ## fn length(xs: List[Int]) -> Int {
    ##     List.inductor[Int](_ => Int, 0, (_, _, ih) => 1 + ih, xs)
    ## }
    ## ```
    @doc.example("builtin-mltt-computation#from_items")
    @doc.example("builtin-mltt-computation#empty_head")
    @doc.example("builtin-mltt-computation#first_head")
    pub fn@<i, v> inductor[X: Type@<i>](
        C: List[X] -> Type@<v>, empty: C(List[X].Empty {}),
        item: (x: X, tail: List[X], ih: C(tail)) -> C(List[X].Item { value: x, rest: tail }),
        xs: List[X]
    ) -> C(xs) {
        match xs {
            List[X].Empty {} => empty,
            List[X].Item { value: let x, rest: let tail } =>
                item(x, tail, List.inductor[X](C, empty, item, tail))
        }
    }
}

## 良基树。每个节点带有标签 `a`，其直接子树由 `B(a)` 索引。
@doc.group("归纳数据")
pub type@<u, v> W[A: Type@<u>, B: A -> Type@<v>] {
    cases {
        ## 由一个标签及其全部直接子树构造节点。
        pub case Sup {
            ## 节点的标签，决定可用的子树索引类型。
            pub field label: A;
            ## 按索引取得该节点的一棵直接子树。
            pub field children: B(label) -> W[A, B];
        }
    }

    ## 用 `step` 处理节点。除标签和子树函数外，步骤还能按索引取得对应子树的归纳结果。
    @doc.example("builtin-mltt-computation#from_tree")
    pub fn@<i, j, w> inductor[X: Type@<i>, Y: X -> Type@<j>](
        C: W[X, Y] -> Type@<w>,
        step: (label: X, children: Y(label) -> W[X, Y], ih: (index: Y(label)) -> C(children(index)))
            -> C(W[X, Y].Sup { label: label, children: children }),
        tree: W[X, Y]
    ) -> C(tree) {
        match tree {
            W[X, Y].Sup { label: let a, children: let branches } =>
                step(a, branches, index => W.inductor[X, Y](C, step, branches(index)))
        }
    }
}

## 载体 A 上从 a 到 b 的内涵同一类型，表面写作 `a ~= b`。
@doc.group("同一与运输")
@doc.example("id-record-construction")
pub primitive type@<k> Id[T: Type@<k>, x: T, y: T] {
    ## 给出从 a 到自身的同一证明，两端按定义相等时也可使用。
    ##
    ## ```spore
    ## static witness: 1 ~= 1 = Id.refl(1);
    ## ```
    @doc.example("builtin-preloaded-names")
    @doc.example("false-reflexivity")
    pub primitive fn@<u> refl[A: Type@<u>](a: A) -> Id[A, a, a];

    ## 沿同一证明进行依赖归纳。证明为 `Id.refl(a)` 时按定义归约为 `base`。
    ##
    ## 固定起点 `a`，让终点 `x` 和见证一起变化。仅依赖自环的动机不能直接传入。
    ## 只关心终点时可用 `builtin.transport`。
    @doc.example("builtin-mltt-computation#from_id")
    @doc.example("id-fixed-endpoint-motive")
    pub primitive fn@<u, v> inductor[A: Type@<u>, a: A, b: A](
        motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
        base: motive(a, Id.refl(a)), proof: Id[A, a, b]
    ) -> motive(b, proof);
}

## 以模块短名构造同一证明，与 `Id.refl(a)` 指向同一声明。
@doc.group("同一与运输")
@doc.example("builtin-preloaded-names")
pub import builtin.Id.refl;

## 沿同一证明把 `F(a)` 的值运到 `F(b)`。沿 `Id.refl(a)` 运输按定义得到原值。
@doc.group("同一与运输")
@doc.example("builtin-mltt")
pub fn@<u, v> transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Id[A, a, b], value: F(a)
) -> F(b) {
    Id.inductor[A, a, b]((x, _) => F(x), value, p)
}

## 反转同一证明的方向，从 `a ~= b` 得到 `b ~= a`。
@doc.group("同一与运输")
pub fn@<u> symm[A: Type@<u>, a: A, b: A](p: a ~= b) -> (b ~= a) {
    transport[A, a, b](x => x ~= a, p, Id.refl(a))
}

## 按先 p 后 q 的顺序连接两个同一证明，得到从 a 到 c 的证明。
@doc.group("同一与运输")
pub fn@<u> compose[A: Type@<u>, a: A, b: A, c: A](p: a ~= b, q: b ~= c) -> (a ~= c) {
    transport[A, b, c](x => a ~= x, q, p)
}

## 将函数 f 作用于同一证明的两端，得到 `f(a) ~= f(b)`。
@doc.group("同一与运输")
pub fn@<u, v> congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: a ~= b
) -> (f(a) ~= f(b)) {
    transport[A, a, b](x => f(a) ~= f(x), p, Id.refl(f(a)))
}

## 要求 A 中任意两个值都有同一证明。
@doc.group("唯一性与外延性")
pub static@<u> Subsingleton: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> (a ~= b);

## 要求 A 中同一对端点之间的任意两个同一证明自身也相等。
@doc.group("唯一性与外延性")
pub static@<u> UniqueId: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> Subsingleton[a ~= b];

## 用 `UniqueId[A]` 的证据证明同端点的 p 和 q 相等。
@doc.group("唯一性与外延性")
pub fn@<u> squash[A: Type@<u>, a: A, b: A](
    unique: UniqueId[A], p: a ~= b, q: a ~= b
) -> (p ~= q) {
    unique(a, b)(p, q)
}

## 第一阶段的函数外延性公设，由逐点同一得到依赖函数之间的同一。
@doc.group("唯一性与外延性")
pub axiom fn@<u, v> funext[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](pointwise: (x: A) -> (f(x) ~= g(x))) -> (f ~= g);
