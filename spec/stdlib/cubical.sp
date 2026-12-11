# 本模块是第二阶段的 Cartesian-Minimal 立方标准库（cubical），不默认预加载。
# 调用方须显式 `import cubical;`。未来进入第二阶段后，本模块将迁回 builtin，
# 以此处的立方 Id 与 funext 定理无缝替换 builtin 第一阶段的纯 MLTT 声明与公设。

# 立方路径与 Kan 契约
pub static@<u> Path: [A: Type@<u>, a: A, b: A] -> Type@<u> =
    [A, a, b] => @i -> A@[i = 0 => a, i = 1 => b];

pub static@<u> path_refl: [A: Type@<u>, a: A] -> Path[A, a, a] =
    [A, a] => @_ => a;

pub static@<u> UniquePath: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> (p: a ~~ b, q: a ~~ b) -> (p ~~ q);

pub fn@<u> path_squash[A: Type@<u>, a: A, b: A](
    unique: UniquePath[A], p: Path[A, a, b], q: Path[A, a, b]
) -> Path[Path[A, a, b], p, q] {
    unique(a, b)(p, q)
}

# 维度没有对径。反转是把常值路径沿 p 运到另一端。
pub fn@<u> path_symm[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Path[A, b, a] {
    path_transport[A, a, b](x => Path[A, x, a], p, path_refl[A, a])
}

pub fn@<u, v> path_congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: Path[A, a, b]
) -> Path[B, f(a), f(b)] { @i => f(p@i) }

pub fn@<u, v> function_path_from_pointwise[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](pointwise: (x: A) -> Path[B(x), f(x), g(x)]) -> Path[(x: A) -> B(x), f, g] {
    @i => (x: A) => pointwise(x)@i
}

# Kan 运输与路径归纳各自给出反身情形的见证。
pub primitive fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b);

pub primitive fn@<u, v> path_transport_refl[A: Type@<u>, a: A](
    F: A -> Type@<v>, value: F(a)
) -> Path[F(a), path_transport[A, a, a](F, path_refl[A, a], value), value];

pub fn@<u> path_compose[A: Type@<u>, a: A, b: A, c: A](
    p: Path[A, a, b], q: Path[A, b, c]
) -> Path[A, a, c] {
    path_transport[A, b, c](x => Path[A, a, x], q, p)
}

pub primitive fn@<u, v> path_induction[A: Type@<u>, a: A, b: A](
    motive: (x: A, witness: Path[A, a, x]) -> Type@<v>,
    base: motive(a, path_refl[A, a]), path: Path[A, a, b]
) -> motive(b, path);

pub primitive fn@<u, v> path_induction_refl[A: Type@<u>, a: A](
    motive: (x: A, witness: Path[A, a, x]) -> Type@<v>, base: motive(a, path_refl[A, a])
) -> (path_induction[A, a, a](motive, base, path_refl[A, a]) ~~ base);

# 第二阶段具备 Kan 结构的独立同一类型族，与 builtin 中的 Id 接口保持一致。
# 在迁回 builtin 之前显式写作 Id[A, a, b]，避免与固定指向 builtin.Id 的 ~= 混淆。
pub primitive static@<u> Id: [A: Type@<u>, a: A, b: A] -> Type@<u>;
pub primitive static@<u> refl: [A: Type@<u>, a: A] -> Id[A, a, a];
pub primitive fn@<u, v> id_induction[A: Type@<u>, a: A, b: A](
    motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
    base: motive(a, refl[A, a]), proof: Id[A, a, b]
) -> motive(b, proof);

pub fn@<u, v> transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Id[A, a, b], value: F(a)
) -> F(b) {
    id_induction[A, a, b]((x, _) => F(x), value, p)
}

pub fn@<u> symm[A: Type@<u>, a: A, b: A](p: Id[A, a, b]) -> Id[A, b, a] {
    transport[A, a, b](x => Id[A, x, a], p, refl[A, a])
}

pub fn@<u> compose[A: Type@<u>, a: A, b: A, c: A](
    p: Id[A, a, b], q: Id[A, b, c]
) -> Id[A, a, c] {
    transport[A, b, c](x => Id[A, a, x], q, p)
}

pub fn@<u, v> congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: Id[A, a, b]
) -> Id[B, f(a), f(b)] {
    transport[A, a, b](x => Id[B, f(a), f(x)], p, refl[B, f(a)])
}

pub static@<u> Subsingleton: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> Id[A, a, b];

pub static@<u> UniqueId: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> Subsingleton[Id[A, a, b]];

pub fn@<u> squash[A: Type@<u>, a: A, b: A](
    unique: UniqueId[A], p: Id[A, a, b], q: Id[A, a, b]
) -> Id[Id[A, a, b], p, q] {
    unique(a, b)(p, q)
}

pub fn@<u> id_to_path[A: Type@<u>, a: A, b: A](p: Id[A, a, b]) -> Path[A, a, b] {
    transport[A, a, b](x => Path[A, a, x], p, path_refl[A, a])
}

pub fn@<u> path_to_id[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Id[A, a, b] {
    path_transport[A, a, b](x => Id[A, a, x], p, refl[A, a])
}

# 由 Path 推导的普通函数外延性定理，与 builtin.funext 签名完全一致。
pub fn@<u, v> funext[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](pointwise: (x: A) -> Id[B(x), f(x), g(x)]) -> Id[(x: A) -> B(x), f, g] {
    path_to_id[(x: A) -> B(x), f, g](
        function_path_from_pointwise[A, B, f, g](x => id_to_path[B(x), f(x), g(x)](pointwise(x)))
    )
}
