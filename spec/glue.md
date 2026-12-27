# Cartesian 合成与 Glue

给定一个类型 B，若在某些面上另有类型 T 和等价 `T ≃ B`，`Glue` 构造一个在这些面上直接计算为 T 的类型。选择两个端点作面，就能把等价变成类型路径。选择合成的侧面和对角面，就能在宇宙中合成类型。两者使用同一套引入、消去和计算规则。

本篇登记 `documented` 的内核规则。`≡` 表示定义相等，`~~` 表示需要证据的路径。方程中的面系统、`U` 和 `Equiv` 等均为推导记号。源码入口仍由[文法](grammar/spore.ohm)和[核心契约](contracts/builtin.sp)确定。

| 要做的事 | 使用的操作 | 适用范围 |
| --- | --- | --- |
| 沿同一证明或路径运输值 | `Id.transport`、`Path.transport` | [已有源码契约](semantics.md#s-path)，两种消去的计算律不同 |
| 在两种相等证据间转换 | `Id.to_path`、`Path.to_id` | 显式转换，不把证据反射成定义相等 |
| 沿类型族从 r 转到 s | `coe T (r → s) a` | 内核原语 |
| 在固定载体上取合成结果 | `hcom A (r → s) a u` | 内核原语，固定的是 A，侧面的值可以变化 |
| 得到整条填充并取值 | `fill`、`fill@s` | [对目标维度抽象](dimensions.md#对目标维度抽象)，依赖合成 `com` 也可推导 |
| 在局部面上替换等价类型 | `Glue`、`glue`、`unglue` | 内核类型构造、引入和消去 |
| 在等价与类型路径间转换 | `Equiv.to_path`、`Path.to_equiv` | 满足下文宇宙前提时的派生操作，尚未加入核心契约 |

## D-kan

在维度 z 上的 Kan 类型族 T 中，`coe T (r → s) a : T@s` 将 `a : T@r` 转到目标纤维。若 A 沿 z 固定，`hcom A (r → s) a u : A` 接受初值 `a : A` 与局部侧面 `β ⇒ z.u@z`。β 不依赖 z，可以取空面。各分支在交集上定义相等，β 上 `u@r ≡ a`。下面三条方程在任意维度代入后仍须成立。

```text
       coe T (r → r) a     ≡ a
       hcom A (r → r) a u  ≡ a
β  ⊢   hcom A (r → s) a u  ≡ u@s
```

r 与 s 可以起初不同，后由代入变成同一维度。即使 T 为常值族，`0 → 1` 也不能使用 `r → r` 的方程。`Path.transport(F, p, x)` 对应沿 `@i => F(p@i)` 从 0 到 1 的转换，反身路径上的一般计算律仍由 `Path.transport_refl` 给出。

## S-glue

内核面条件由空面、全面、维度等式以及有限交、并组成。等式可含环境维度和对角线。`∀z.α` 表示 α 在新鲜维度 z 上成立，可将 z 代为任意坐标。例如 `(z = 0) | (z = 1)` 在两个端点都成立，但不覆盖自由的 z。代入可以激活对角面，因此先前未触发的面方程要在代入后重新检查。这些规则不扩大[源码边界](dimensions.md#s-boundary-scope边界的绑定与形成)的作用域。

设 A、B 为同层的 Kan 类型。纯函数 `f : A -> B` 的等价证据给出每个纤维的可缩性。这里沿用 [`is_contr`](semantics.md#s-path) 的路径定义。

```text
fiber(f, y)  := (x : A, p : f(x) ~~ y)
is_equiv(f)  := (y : B) -> is_contr(fiber(f, y))
Equiv[A, B]  := (forward : A -> B, proof : is_equiv(forward))
```

设 B 在整个上下文中为 Kan 类型。在 α 下给出同层的 Kan 类型 T 和 `e : Equiv[T, B]`，记 `f = e.forward`。多个分支合成一个局部系统时，交集上的类型、函数和等价证据都须定义相等。各分支没有优先级，函数间的逐点路径不能替代这个检查。

```text
G := Glue(B, [α ⇒ (T, e)])
α  ⊢   G ≡ T
```

G 与 B 同层。引入 `glue([α ⇒ t], b) : G` 要求全局 `b : B`、局部 `α ⊢ t : T`，且 `α ⊢ f(t) ≡ b`。消去 `unglue(g) : B` 要求 `g : G`。当面条件尚未决定时，不能将 G 当作 B 直接展开。

## D-glue

```text
α  ⊢   glue([α ⇒ t], b) ≡ t
α  ⊢   unglue(g) ≡ f(g)
       unglue(glue([α ⇒ t], b)) ≡ b
       glue([α ⇒ g], unglue(g)) ≡ g
```

合成的侧面 β 与类型的粘合面 α 分别给出值约束和类型约束。两者都必须保留。

**固定 G 上的合成。** 在 α 上先合成局部填充 `v@i := hcom T (r → i) a u`。对 B 合成时，除原侧面经 `unglue` 得到的值外，增加 α 上的 `f(v@i)`。

```text
b := hcom B (r → s) (unglue(a))
       [β ⇒ i.unglue(u@i), α ⇒ i.f(v@i)]
hcom G (r → s) a u ≡ glue([α ⇒ v@s], b)
```

两支在交集上都给出 `f(u@i)`。当 `r = s` 时，由 G 的 η 方程恢复 a。不能假定任意等价函数定义地保持合成。

**沿变化的 G 转换。** 现在 B、T、e、α 都可以依赖 z。令 `δ = ∀z.α`，`ε = δ | (r = s)`。在 δ 上整条线都属于 T，可取 `v@i := coe T (r → i) a`。按以下步骤计算 `coe G (r → s) a`。

1. 在 B 内做[依赖合成](dimensions.md#对目标维度抽象)，取 `b := com B (r → s) (unglue(a)) [δ ⇒ i.unglue(v@i)]`。在 ε 上令局部结果 g 分别为 δ 上的 `v@s` 和 `r = s` 上的 a。两支在交集上相同，且 `unglue(g) ≡ b`。
2. 在 `α@s` 上，`fiber(f@s, b)` 可缩。在与 ε 的交集上已有 `(g, Path.refl(b))`。沿收缩中心到这些指定值的路径做齐次合成，把它们延拓为整个 `α@s` 上的 `(t, p)`，其中 `p : (f@s)(t) ~~ b`。
3. 为得到引入式所需的定义相等，在 `B@s` 内反向合成。取 `b′ := hcom (B@s) (1 → 0) b [α@s ⇒ j.p@j, ε ⇒ j.unglue(g)]`。返回 `glue([α@s ⇒ t], b′)`。此时 `α@s` 上 `b′ ≡ (f@s)(t)`，ε 上返回 g。

δ 强制结果在整条线都落入局部类型时按 T 的 `coe` 计算。若只在目标端落入局部类型，第二步仍可得到所需的 t。对角分支保证代入后起止维度相同时精确恢复 a。

## D-universe-composition

以 U 表示某层的宇宙，要求它分类的类型带有在代入下稳定的 Kan 操作，且对上述 `Glue`、等价证据所需的类型构造封闭。暂省略类型编码与解码。U 本身位于上一层，合成的结果仍属于 U。这里沿用[非累积层级](semantics.md#s-universe-cumulativity)，不做层级缩小。

给定 `B : U`，侧面 `β ⇒ z.T@z : U` 在起点满足 `T@r ≡ B`。沿侧面**从目标返回起点**得到 `coe_equiv(T, s → r) : Equiv[T@s, B]`，方向由 `Glue` 的基底 B 决定。

```text
hcom U (r → s) B [β ⇒ z.T@z] ≡
    Glue(B, [β     ⇒ (T@s, coe_equiv(T, s → r)),
             r = s ⇒ (B, identity(B))])
```

这里 `coe_equiv` 表示把一次转换及其等价证据配成一对。它的函数为 `x => coe T (s → r) x`。等价证据从 `T@s` 的恒等等价证据出发，沿 `@j => is_equiv(x => coe T (s → j) x)` 从 s 转到 r。这样在 `r = s` 上函数和证据都按同端点方程计算为对应的恒等数据。多条侧面在交集上给出同一条类型线，使用同一构造得到相容的等价。

由 `S-glue`，β 上结果为 `T@s`，对角面上结果为 B。对 s 抽象即得宇宙填充。该推导不调用单价性，不需要独立的 `fhcom` 类型构造。

## S-univalence

在满足上述前提的 U 中，取 `A, B : U` 和 `e : Equiv[A, B]`。等价转路径使用下式，右端显式给出恒等等价以保证端点计算。

```text
Equiv.to_path(e) := @i => Glue(B, [
    i = 0 ⇒ (A, e),
    i = 1 ⇒ (B, identity(B))
])
Equiv.to_path(e)@0 ≡ A
Equiv.to_path(e)@1 ≡ B
Path.to_equiv(p)   := coe_equiv(p, 0 → 1)       对 p : A ~~ B
```

`Path.to_equiv` 的前向函数沿 p 从 0 转到 1。两个端点面不相交，也不要求它们覆盖整个维度。等价转路径无需独立的 `V`。需要验证的计算与往返性质均为路径。

```text
coe (Equiv.to_path(e)) (0 → 1) x ~~ e.forward(x)
Path.to_equiv(Equiv.to_path(e)) ~~ e
Equiv.to_path(Path.to_equiv(p)) ~~ p
```

第一条路径可由中间转换 `coe (Equiv.to_path(e)) (0 → i) x` 投射到 B 再反向得到。两个端点的定义计算不授予一般的运输重写规则。例如，取 e 为布尔取反等价，路径的两个端点都是 `Bool`，运输却应交换 `true` 和 `false`。沿这条路径先用 `Path.to_id` 再用 `Id.transport` 也要保留该行为。[擦除](semantics.md#d-erasure)不能只比较两个端点。

## 适用边界与验证

- **宇宙。** `Type@<u>` 可以作路径载体，但还容纳 `Ref`、`ByteBuffer`、`HostHandle` 和运行时函数。仅有 `A : Type@<u>` 不能推出 A 为 Kan 类型。U 是上述推导的前提，未引入可量化的 `Kan` 子宇宙，也未宣称对现有 `Type` 无条件成立。对一般类型路径使用 `Path.to_equiv` 前要核实整条类型族，不能只看两端。
- **效果与同一消去。** 保留 `->`、`~>` 和纯度多态，不增加公开的 `IO` 类型。`Id.induct` 的消去范围比路径运输更广。把单价性接入源码前还须说明经 `Path.to_id` 在含引用的族中运输时如何保持别名与读写行为。上述推导未提供这种运行时语义。
- **验证。** [Cartesian 推导与独立的计算模型](../proofs/README.md#验证边界)分别检查面、填充与往返性质。依赖函数、依赖对、归纳族、`Id` 和带边界的维度类型仍需逐项验证 Kan 算法、转换判定与保型。高阶归纳类型的构造和消去需另给规则。现有源码案例只覆盖已声明的路径与运输操作。

构造依据为 [Angiuli 等，Syntax and models of Cartesian cubical type theory，第 2.11–2.12 节](https://doi.org/10.1017/S0960129521000347)。这里针对分开的 `coe` 与 `hcom` 分别说明对齐条件。
