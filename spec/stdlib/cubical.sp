## 显式 `import cubical;` 后可使用立方路径、沿路径的运输和本模块的同一类型。

## 从 a 到 b 的立方路径。写作 `a ~~ b`，沿维度的两个端点分别取 a 和 b。
@doc.group("立方路径")
@doc.example("path-record-construction")
pub primitive type@<k> Path[T: Type@<k>, x: T, y: T] {
    ## 构造停在 a 的常值路径。
    pub fn@<u> refl[A: Type@<u>](a: A) -> Path[A, a, a] { @_ => a }

    ## 沿路径作依赖归纳，返回 `motive(b, path)`。反身情形的计算见 `Path.inductor_refl`。
    @doc.example("identity-path-bridges")
    pub primitive fn@<u, v> inductor[A: Type@<u>, a: A, b: A](
        motive: (x: A, witness: Path[A, a, x]) -> Type@<v>,
        base: motive(a, Path.refl(a)), path: Path[A, a, b]
    ) -> motive(b, path);

    ## 给出 `Path.inductor(motive, base, Path.refl(a)) ~~ base` 的见证。
    ## 对任意动机都能使用这条路径。两端按定义相等时也可以写常值路径。
    ##
    ## 与 `builtin.Id.inductor` 的计算规则不同，这里一般需要显式提供路径见证。
    ## 反例展示了直接写 `Path.refl(d)` 缺少的定义相等。
    @doc.example("path-isset")
    @doc.example("path-induction-refl-not-defeq")
    pub primitive fn@<u, v> inductor_refl[A: Type@<u>, a: A](
        motive: (x: A, witness: Path[A, a, x]) -> Type@<v>, base: motive(a, Path.refl(a))
    ) -> (Path.inductor[A, a, a](motive, base, Path.refl(a)) ~~ base);
}

## 要求 A 中任意两条同端点路径之间也存在路径。
@doc.group("立方路径")
pub static@<u> UniquePath: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> (p: a ~~ b, q: a ~~ b) -> (p ~~ q);

## 用 `UniquePath[A]` 的证据构造从路径 p 到路径 q 的路径。
@doc.group("立方路径")
pub fn@<u> path_squash[A: Type@<u>, a: A, b: A](
    unique: UniquePath[A], p: Path[A, a, b], q: Path[A, a, b]
) -> Path[Path[A, a, b], p, q] {
    unique(a, b)(p, q)
}

## 反转路径的方向，得到从 b 到 a 的路径。
@doc.group("立方路径")
pub fn@<u> path_symm[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Path[A, b, a] {
    # 维度没有对径，通过沿 p 运输常值路径来反转方向。
    path_transport[A, a, b](x => Path[A, x, a], p, Path.refl(a))
}

## 逐点将 f 作用于 p，得到连接 `f(a)` 和 `f(b)` 的路径。
@doc.group("立方路径")
pub fn@<u, v> path_congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: Path[A, a, b]
) -> Path[B, f(a), f(b)] { @i => f(p@i) }

## 把每个输入处的路径组成依赖函数之间的一条路径。
@doc.group("立方路径")
pub fn@<u, v> function_path_from_pointwise[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](pointwise: (x: A) -> Path[B(x), f(x), g(x)]) -> Path[(x: A) -> B(x), f, g] {
    @i => (x: A) => pointwise(x)@i
}

## 沿路径 p 把 `F(a)` 的值运到 `F(b)`，由立方 Kan 运算提供。
@doc.group("立方路径")
pub primitive fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b);

## 给出从沿常值路径的运输结果到原值的路径。
@doc.group("立方路径")
@doc.example("path-isset")
@doc.example("path-transport-refl-not-defeq")
pub primitive fn@<u, v> path_transport_refl[A: Type@<u>, a: A](
    F: A -> Type@<v>, value: F(a)
) -> Path[F(a), path_transport[A, a, a](F, Path.refl(a), value), value];

## 先经过 p 再经过 q，构造从 a 到 c 的路径。
@doc.group("立方路径")
pub fn@<u> path_compose[A: Type@<u>, a: A, b: A, c: A](
    p: Path[A, a, b], q: Path[A, b, c]
) -> Path[A, a, c] {
    path_transport[A, b, c](x => Path[A, a, x], q, p)
}

## 具有 Kan 结构的同一类型。在本模块中用 `Id[A, a, b]` 显式表示。
@doc.group("立方同一")
pub primitive type@<k> Id[T: Type@<k>, x: T, y: T] {
    ## 构造 `cubical.Id[A, a, a]` 的反身证明。
    pub primitive fn@<u> refl[A: Type@<u>](a: A) -> Id[A, a, a];

    ## 沿立方同一证明作依赖归纳。证明为本模块的 `Id.refl(a)` 时按定义返回 `base`。
    @doc.example("identity-path-bridges")
    pub primitive fn@<u, v> inductor[A: Type@<u>, a: A, b: A](
        motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
        base: motive(a, Id.refl(a)), proof: Id[A, a, b]
    ) -> motive(b, proof);
}

## 以模块短名构造同一证明，与 `Id.refl(a)` 指向同一声明。
@doc.group("立方同一")
pub import cubical.Id.refl;

## 沿本模块的同一证明运输依赖值。沿 `Id.refl(a)` 运输按定义返回原值。
@doc.group("立方同一")
pub fn@<u, v> transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Id[A, a, b], value: F(a)
) -> F(b) {
    Id.inductor[A, a, b]((x, _) => F(x), value, p)
}

## 交换立方同一证明的两个端点。
@doc.group("立方同一")
pub fn@<u> symm[A: Type@<u>, a: A, b: A](p: Id[A, a, b]) -> Id[A, b, a] {
    transport[A, a, b](x => Id[A, x, a], p, Id.refl(a))
}

## 按先 p 后 q 的顺序连接两个立方同一证明。
@doc.group("立方同一")
pub fn@<u> compose[A: Type@<u>, a: A, b: A, c: A](
    p: Id[A, a, b], q: Id[A, b, c]
) -> Id[A, a, c] {
    transport[A, b, c](x => Id[A, a, x], q, p)
}

## 将函数作用于立方同一证明的两端，得到两个函数值之间的同一证明。
@doc.group("立方同一")
pub fn@<u, v> congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: Id[A, a, b]
) -> Id[B, f(a), f(b)] {
    transport[A, a, b](x => Id[B, f(a), f(x)], p, Id.refl(f(a)))
}

## 要求 A 中任意两个值之间都有本模块的同一证明。
@doc.group("立方同一")
pub static@<u> Subsingleton: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> Id[A, a, b];

## 要求同一对端点之间的任意两个立方同一证明自身也相等。
@doc.group("立方同一")
pub static@<u> UniqueId: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> Subsingleton[Id[A, a, b]];

## 给定 `UniqueId[A]`，构造同端点的两个立方同一证明之间的同一证明。
@doc.group("立方同一")
pub fn@<u> squash[A: Type@<u>, a: A, b: A](
    unique: UniqueId[A], p: Id[A, a, b], q: Id[A, a, b]
) -> Id[Id[A, a, b], p, q] {
    unique(a, b)(p, q)
}

## 把 `cubical.Id` 证明转为同端点的立方路径。
@doc.group("路径与同一的转换")
@doc.example("identity-path-bridges")
@doc.example("id-to-path-implicit")
pub fn@<u> id_to_path[A: Type@<u>, a: A, b: A](p: Id[A, a, b]) -> Path[A, a, b] {
    transport[A, a, b](x => Path[A, a, x], p, Path.refl(a))
}

## 沿路径运输反身证明，得到同端点的 `cubical.Id` 证明。
@doc.group("路径与同一的转换")
@doc.example("identity-path-bridges")
@doc.example("path-to-id-implicit")
pub fn@<u> path_to_id[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Id[A, a, b] {
    path_transport[A, a, b](x => Id[A, a, x], p, Id.refl(a))
}

## 由逐点的立方同一证明得到依赖函数的同一证明。该定理由逐点路径构造。
@doc.group("路径与同一的转换")
@doc.example("identity-path-bridges")
pub fn@<u, v> funext[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](pointwise: (x: A) -> Id[B(x), f(x), g(x)]) -> Id[(x: A) -> B(x), f, g] {
    path_to_id[(x: A) -> B(x), f, g](
        function_path_from_pointwise[A, B, f, g](x => id_to_path[B(x), f(x), g(x)](pointwise(x)))
    )
}
