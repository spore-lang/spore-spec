{-# OPTIONS --safe --without-K #-}

-- Relate a materialized value to a head without forcing its fields.
-- A suspended argument carries a proof of what will happen *if* it is
-- demanded. Nothing requires that proof to be used, or used only once.
open import Inference.Program.Syntax

module Inference.Program.Simulation {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Match Name
open import Inference.Program.Machine D
import Inference.Program.Demand D as W
open import Inference.Program.Continuation D using (module Identity)
import Evidence.Matrix as M

private
  variable
    v w x y z : Value
    l h : W.Arg
    a b c : W.Head
    ρ ξ : Env
    θ φ : W.Bindings
    k : Pair
    s : Side
    r : Retry
    p q : Pattern
    t : Term
    j : Job

-- The client can resume with less access than the original evaluation.
-- For that simulation retain the source run of every suspension.
-- Once no more client steps are needed, ordinary demand evidence suffices.
data Basis : Set where
  demanded : Basis
  sourced : (ℕ → Value) → Basis

private
  assign : Basis → ℕ → Value
  assign demanded = neutral
  assign (sourced σ) = σ

  variable
    σ : ℕ → Value

mutual
  data HeadAt (o : Basis) : Value → W.Head → Set where
    other′ : ∀ {xs i} → HeadAt o (restrict xs (assign o i)) (W.scalar (other xs i))
    slot : ∀ {i} → HeadAt o (assign o i) (W.scalar (neutral i))
    num : ∀ {i} → HeadAt o (lit i) (W.scalar (lit i))
    bit′ : ∀ {b} → HeadAt o (flag b) (W.scalar (flag b))
    unit′ : HeadAt o one (W.scalar one)
    empty′ : HeadAt o none (W.scalar none)
    name : ∀ {f} → HeadAt o (global f) (W.scalar (global f))
    pair′ : ArgAt o x l → ArgAt o y h → HeadAt o (pack k x y) (W.record′ k l h)
    tag′ : ArgAt o x l → HeadAt o (wrap s x) (W.case′ s l)
    lambda : EnvAt o ρ θ → HeadAt o (closure t ρ) (W.function t θ)

  data ArgAt : Basis → Value → W.Arg → Set where
    later : W.force l W.⇓ a → HeadAt demanded x a → ArgAt demanded x l
    present : HeadAt (sourced σ) x a → ArgAt (sourced σ) x (W.now a)
    delayed : Runs (run t ρ) x → EnvAt (sourced σ) ρ θ → ArgAt (sourced σ) x (W.delay t θ)

  data EnvAt (o : Basis) : Env → W.Bindings → Set where
    nil′ : EnvAt o [] []
    push : ArgAt o v l → EnvAt o ρ θ → EnvAt o (v ∷ ρ) (l ∷ θ)

-- The same stored suspension determines a unique result for a fixed
-- implementation and assignment. Delays keep their source environment,
-- so this also works for a value that cannot be fully read as data.
module Source (τ : ℕ → Value) where
  mutual
    head : HeadAt (sourced τ) x a → HeadAt (sourced τ) y a → x ≡ y
    head other′ other′ = refl
    head slot slot = refl
    head num num = refl
    head bit′ bit′ = refl
    head unit′ unit′ = refl
    head empty′ empty′ = refl
    head name name = refl
    head (pair′ p q) (pair′ u v) = cong₂ (pack _) (argument p u) (argument q v)
    head (tag′ p) (tag′ q) = cong (wrap _) (argument p q)
    head (lambda p) (lambda q) = cong (closure _) (environment p q)

    argument : ArgAt (sourced τ) x l → ArgAt (sourced τ) y l → x ≡ y
    argument (present p) (present q) = head p q
    argument (delayed p e) (delayed q f) with environment e f
    ... | refl = unique (complete p) (complete q)

    environment : EnvAt (sourced τ) ρ θ → EnvAt (sourced τ) ξ θ → ρ ≡ ξ
    environment nil′ nil′ = refl
    environment (push p e) (push q f) = cong₂ _∷_ (argument p q) (environment e f)

Represents = HeadAt demanded
Available = ArgAt demanded
Aligned = EnvAt demanded

append : ∀ {o} → EnvAt o ρ θ → EnvAt o ξ φ → EnvAt o (ρ ++ ξ) (θ ++ φ)
append nil′ ys = ys
append (push x xs) ys = push x (append xs ys)

-- Only require a head decision when the materialized probe made one.
Decides : Pattern → W.Head → Result → Set
Decides p u blocked = ⊤
Decides p u failed = W.TestsHead p u W.reject
Decides p u (found xs) = Σ W.Bindings λ ys → W.TestsHead p u (W.accept ys) × Aligned xs ys

private
  annotated′ : ∀ {ty p} r → Decides p a r → Decides (annotated ty p) a r
  annotated′ blocked _ = tt
  annotated′ failed h = W.ascribed h
  annotated′ (found _) (xs , h , e) = xs , W.ascribed h , e

  literal : ∀ {p u} b → W.TestsHead p u (W.literal b) → Decides p u (literal-result b)
  literal false h = h
  literal true h = [] , h , nil′

  variant : ∀ {s p} o → W.force l W.⇓ a → Decides p a o → Decides (tag s p) (W.case′ s l) o
  variant blocked _ _ = tt
  variant failed f d = W.unwrap (W.examine f d)
  variant (found _) f (xs , d , e) = xs , W.unwrap (W.examine f d) , e

  reroute : ∀ {dir u v} → Columns.Picks dir x y u v → Available x l → Available y h →
    Σ W.Arg λ a → Σ W.Arg λ b → W.Routes dir l h a b × Available u a × Available v b
  reroute Columns.head f g = _ , _ , W.front , f , g
  reroute Columns.tail f g = _ , _ , W.back , g , f
  reroute (Columns.deep p) f (later d (pair′ g h)) with reroute p g h
  ... | _ , _ , r , l , k = _ , _ , W.descend d r , l , later W.ready (pair′ f k)

  product′ : ∀ {k p q dir u v} → W.Routes dir l h u v → ∀ i j →
    W.force u W.⇓ a → W.force v W.⇓ b → Decides p a i → Decides q b j →
    Decides (ordered dir k p q) (W.record′ k l h) (combine i j)
  product′ _ blocked _ _ _ _ _ = tt
  product′ r failed _ f _ d _ = W.short refl r (W.examine f d)
  product′ _ (found _) blocked _ _ _ _ = tt
  product′ r (found _) failed f g (_ , d , _) e = W.both refl r (W.examine f d) (W.examine g e)
  product′ r (found _) (found _) f g (xs , d , a) (ys , e , b) =
    xs ++ ys , W.both refl r (W.examine f d) (W.examine g e) , append a b

tests : ∀ p → Represents v a → Decides p a (probe p v)
tests {v} (annotated ty p) h = annotated′ {ty = ty} {p = p} (probe p v) (tests p h)
tests (discard _) _ = [] , W.ignore , nil′
tests bind r = _ , W.capture , push (later W.ready r) nil′
tests {v} (number i) h with inspect (number i) v | h
... | unseen | _ = tt
... | digit {j = j} | num = literal (M.matches (M.int i) j) W.numeral
... | residual {xs = xs} | other′ with M.present i xs
...   | yes p = W.excluded p
...   | no _ = tt
tests {v} (test b) h with inspect (test b) v | h
... | unseen | _ = tt
... | truth {c = c} | bit′ = literal (M.matches (M.bool b) c) W.truth
tests {v} empty h with inspect empty v | h
... | unseen | _ = tt
... | is-empty | empty′ = [] , W.empty-list , nil′
... | is-item | pair′ _ _ = W.nonempty
tests {v} (tag s p) h with inspect (tag s p) v | h
... | unseen | _ = tt
... | wrong-left | tag′ _ = W.different
... | wrong-right | tag′ _ = W.different′
... | unwrap {x = x} | tag′ (later f d) = variant (probe p x) f (tests p d)
tests {v} (ordered dir k p q) h with inspect (ordered dir k p q) v | h
... | unseen | _ = tt
... | is-absent | empty′ = W.absent
... | members {x = x} {y = y} | pair′ f g with Columns.pick dir x y
...   | miss = tt
...   | hit (i , j , h) with reroute h f g
...     | _ , _ , r , later l a , later u b =
  product′ r (probe p i) (probe q j) l u (tests p a) (tests q b)

-- Interpret a strict job under arbitrary related delayed substitutions.
Observed : W.Request → Value → Set
Observed j v = Σ W.Head λ u → (j W.⇓ u) × Represents v u

private
  transform : ∀ {i j} → (∀ {a} → i W.⇓ a → j W.⇓ a) → Observed i v → Observed j v
  transform f (u , p , r) = u , f p , r

  suspend : Observed (W.force l) v → Available v l
  suspend (_ , p , r) = later p r

  data RetryAt : Retry → W.Retry → Set where
    waiting : ∀ {bs i} → Represents x a → Aligned ρ θ →
      RetryAt (retry x ρ i bs) (W.retry a θ bs)

  Meaning : Job → Value → Set
  Meaning (return u) v = u ≡ v
  Meaning (run t ρ) v = ∀ {θ} → Aligned ρ θ → Observed (W.run t θ) v
  Meaning (call-zero f) v = Observed (W.run (body (D f)) []) v
  Meaning (apply f x) v = ∀ {a l} → Represents f a → Available x l → Observed (W.apply a l) v
  Meaning (select r) v = ∀ {r′} → RetryAt r r′ → Observed (W.select r′) v
  Meaning (guards r gs t ρ) v = ∀ {r′ θ} → RetryAt r r′ → Aligned ρ θ → Observed (W.guards r′ gs t θ) v

  -- Reconstruct a continuation from the end of the strict reduction.
  -- Each frame records the denotation of the subcomputations that
  -- remain. At a beta step this produces a *suspension*, not a demand.
  Then : Job → (Value → Set) → Set
  Then j P = Σ Value λ u → Meaning j u × P u

  Arm : Retry → Tests → Term → Env → Result → Value → Set
  Arm r gs t ρ blocked _ = ⊥
  Arm r gs t ρ failed w = Meaning (select r) w
  Arm r gs t ρ (found xs) w = Meaning (guards r gs t (xs ++ ρ)) w

  Rest : Retry → Tests → Term → Env → Result → (Value → Set) → Set
  Rest r gs t ρ o P = Σ Value λ w → Arm r gs t ρ o w × P w

  After : Stack → Value → Value → Set
  After [] z v = v ≡ z
  After (fun x ρ ∷ k) z f = Then (run x ρ) λ u → Then (apply f u) (After k z)
  After (arg f ∷ k) z u = Then (apply f u) (After k z)
  After (first c t ρ ∷ k) z v = Then (run t ρ) λ w → After k z (pack c v w)
  After (second c u ∷ k) z v = After k z (pack c u v)
  After (side c ∷ k) z v = After k z (wrap c v)
  After (let-body t ρ ∷ k) z v = Then (run t (v ∷ ρ)) (After k z)
  After (cases bs ρ ∷ k) z v = Then (select (retry v ρ 0 bs)) (After k z)
  After (guard r p gs b ρ ∷ k) z v = Rest r gs b ρ (probe p v) (After k z)

  Complete : State → Value → Set
  Complete (j ▷ k) z = Then j (After k z)

  resume : ∀ r gs t ρ k o {u} → branch r gs t ρ k o ≡ hit u → Complete u z → Rest r gs t ρ o (After k z)
  resume _ _ _ _ _ blocked ()
  resume _ _ _ _ _ failed refl = id
  resume _ _ _ _ _ (found _) refl = id

  -- A guard and a first pattern use the identical rule. The 'retry'
  -- premise belongs to the outer scope, not the binding environment.
  dispatch : ∀ {gs r′ Q} → ∀ o → Arm r gs t ρ o w →
    RetryAt r r′ → Aligned ρ θ → Decides p a o →
    (∀ {u b} → W.TestsHead p a u → W.choose r′ gs t θ u W.⇓ b → Q W.⇓ b) →
    Observed Q w
  dispatch blocked () _ _ _ _
  dispatch failed d r e h j = transform (j h) (d r)
  dispatch (found _) d r e (_ , h , m) j = transform (j h) (d r (append m e))

  variable
    k′ : Stack
    u : State
    i : ℕ

  lookup : ∀ i → at i ρ ≡ hit v → Meaning (run (var i) ρ) v
  lookup zero () nil′
  lookup (suc _) () nil′
  lookup zero refl (push (later p r) _) = _ , W.local refl p , r
  lookup (suc i) h (push _ xs) with lookup i h xs
  ... | _ , W.local p d , r = _ , W.local p d , r

  earlier : ∀ s → step s ≡ hit u → Complete u z → Complete s z
  earlier (run (var i) ρ ▷ k) p h with at i ρ in q
  ... | hit x with p | h
  ...   | refl | _ , refl , c = x , lookup i q , c
  earlier (run (integer i) ρ ▷ k) refl (_ , refl , c) = _ , (λ _ → _ , W.num , num) , c
  earlier (run (bit b) ρ ▷ k) refl (_ , refl , c) = _ , (λ _ → _ , W.bit′ , bit′) , c
  earlier (run sole ρ ▷ k) refl (_ , refl , c) = _ , (λ _ → _ , W.unit′ , unit′) , c
  earlier (run (nil a) ρ ▷ k) refl (_ , refl , c) = _ , (λ _ → _ , W.empty′ , empty′) , c
  earlier (run (put k x y) ρ ▷ s) refl (v , f , w , g , c) =
    pack k v w , (λ e → _ , W.record-head , pair′ (suspend (f e)) (suspend (g e))) , c
  earlier (run (inject s a x) ρ ▷ k) refl (v , f , c) =
    wrap s v , (λ e → _ , W.variant , tag′ (suspend (f e))) , c
  earlier (run (grow _ _ s x) ρ ▷ k) refl (v , f , c) =
    wrap s v , (λ e → _ , W.tree-head , tag′ (suspend (f e))) , c
  earlier (run (lam a t) ρ ▷ k) refl (_ , refl , c) =
    _ , (λ e → _ , W.lambda , lambda e) , c
  earlier (run (entry f) ρ ▷ k) refl (_ , refl , c) =
    _ , (λ _ → _ , W.acquire , name) , c
  earlier (run (app t x) ρ ▷ k) refl (_ , f , _ , g , w , h , c) =
    w , (λ e → let _ , p , r = f e in transform (W.call p) (h r (suspend (g e)))) , c
  earlier (run (invoke f []) ρ ▷ k) refl (w , g , c) =
    w , (λ _ → transform W.nullary g) , c
  earlier (call-zero f ▷ k) refl (w , g , c) = w , g nil′ , c
  earlier (run (invoke f (x ∷ xs)) ρ ▷ k) refl (w , g , c) =
    w , (λ e → transform W.invoke′ (g e)) , c
  earlier (run (let-in x t) ρ ▷ k) refl (_ , f , w , g , c) =
    w , (λ e → let _ , p , r = f e in transform (W.let′ p) (g (push (later W.ready r) e))) , c
  earlier (run (match x bs) ρ ▷ k) refl (_ , f , w , g , c) =
    w , (λ e → let _ , p , r = f e in transform (W.match′ p) (g (waiting r e))) , c
  earlier (return _ ▷ []) ()
  earlier (return _ ▷ fun _ _ ∷ _) refl h = _ , refl , h
  earlier (return _ ▷ arg _ ∷ _) refl h = _ , refl , h
  earlier (return _ ▷ first _ _ _ ∷ _) refl h = _ , refl , h
  earlier (return _ ▷ second _ _ ∷ _) refl (_ , refl , c) = _ , refl , c
  earlier (return _ ▷ side _ ∷ _) refl (_ , refl , c) = _ , refl , c
  earlier (return _ ▷ let-body _ _ ∷ _) refl h = _ , refl , h
  earlier (return _ ▷ cases _ _ ∷ _) refl h = _ , refl , h
  earlier (return v ▷ guard r p gs b ρ ∷ k) q h =
    v , refl , resume r gs b ρ k (probe p v) q h
  earlier (apply (closure t ρ) v ▷ k) refl (w , h , c) =
    w , (λ { (lambda e) a → transform W.beta (h (push a e)) }) , c
  earlier (apply (global f) v ▷ k) refl (w , h , c) =
    w , (λ { name a → transform W.delta (h (push a nil′)) }) , c
  earlier (apply (lit _) _ ▷ _) ()
  earlier (apply (neutral _) _ ▷ _) ()
  earlier (apply (other _ _) _ ▷ _) ()
  earlier (apply (flag _) _ ▷ _) ()
  earlier (apply none _ ▷ _) ()
  earlier (apply one _ ▷ _) ()
  earlier (apply (wrap _ _) _ ▷ _) ()
  earlier (apply (pack _ _ _) _ ▷ _) ()
  earlier (select (retry _ _ _ end) ▷ _) ()
  earlier (select (retry v ρ i (arm p gs t bs)) ▷ k) q h
    with resume (retry v ρ (suc i) bs) gs t ρ k (probe p v) q h
  ... | w , f , c = w , (λ { (waiting r e) → dispatch (probe p v) f (waiting r e) e (tests p r) W.row }) , c
  earlier (guards r done t ρ ▷ k) refl (w , f , c) =
    w , (λ _ e → transform W.commit (f e)) , c
  earlier (guards r (check p x gs) t ρ ▷ k) refl (v , f , w , h , c) =
    w , (λ d e → let _ , q , r = f e in dispatch (probe p v) h d e (tests p r) (W.guard q)) , c

  recover : ∀ {s} → s ↝ (return v ▷ []) → Complete s v
  recover stop = _ , refl , refl
  recover (move {s} p r) = earlier s p (recover r)

simulate : (run t ρ ▷ []) ↝ (return v ▷ []) → Aligned ρ θ → Observed (W.run t θ) v
simulate p e with recover p
... | _ , f , refl = f e

open import Inference.Program.Readback Name using (Data; parts; payload)

materialize : ∀ {j v} → Observed j v → Data v → W.Reads j v
materialize (_ , p , other′) _ = W.atom p
materialize (_ , p , slot) _ = W.atom p
materialize (_ , p , num) _ = W.atom p
materialize (_ , p , bit′) _ = W.atom p
materialize (_ , p , unit′) _ = W.atom p
materialize (_ , p , empty′) _ = W.atom p
materialize (_ , p , name) (_ , ())
materialize (_ , p , lambda _) (_ , ())
materialize (_ , p , pair′ {x} {y = y} {k = k} (later f l) (later g r)) d =
  let u , v = parts {k} {x} {y} d in
  W.cell p (materialize (_ , f , l) u) (materialize (_ , g , r) v)
materialize (_ , p , tag′ {x} {s = s} (later f h)) d =
  W.side p (materialize (_ , f , h) (payload {s} {x} d))

demand : (run t ρ ▷ []) ↝ (return v ▷ []) → Data v → Aligned ρ θ → W.Reads (W.run t θ) v
demand p d e = materialize (simulate p e) d

agrees : (run t ρ ▷ []) ↝ (return v ▷ []) → Data v → Aligned ρ θ →
  W.Reads (W.run t θ) w → v ≡ w
agrees p d e = W.functional (demand p d e)

-- Read back a concrete sample or an open telescope once, obtaining
-- both interpretations of the exact same head environment.
private
  ready : ∀ o → HeadAt o v a → ArgAt o v (W.now a)
  ready demanded h = later W.ready h
  ready (sourced _) h = present h

  mutual
    prepare : ∀ v o → HeadAt o (Change.val (assign o) v) (W.from-value v)
    prepare (other _ _) _ = other′
    prepare (neutral _) _ = slot
    prepare (lit _) _ = num
    prepare (flag _) _ = bit′
    prepare one _ = unit′
    prepare none _ = empty′
    prepare (global _) _ = name
    prepare (pack k x y) o = pair′ (ready o (prepare x o)) (ready o (prepare y o))
    prepare (wrap s x) o = tag′ (ready o (prepare x o))
    prepare (closure t ρ) o = lambda (prepare-env ρ o)

    prepare-env : ∀ ρ o → EnvAt o (Change.env (assign o) ρ) (W.from-env ρ)
    prepare-env [] _ = nil′
    prepare-env (x ∷ xs) o = push (ready o (prepare x o)) (prepare-env xs o)

freeze : (v : Value) → Σ W.Head (Represents v)
freeze v = W.from-value v , subst (λ x → Represents x (W.from-value v))
  (Identity.unchanged v) (prepare v demanded)

inputs : ∀ ρ → Σ W.Bindings (Aligned ρ)
inputs ρ = W.from-env ρ , subst (λ ξ → Aligned ξ (W.from-env ρ))
  (Identity.same ρ) (prepare-env ρ demanded)

prepared : ∀ σ ρ → EnvAt (sourced σ) (Change.env σ ρ) (W.from-env ρ)
prepared σ ρ = prepare-env ρ (sourced σ)

-- Substitute in the stored inputs, never in the binding syntax.
-- A neutral slot can be instantiated with a closure or a record.
module Instantiate (σ : ℕ → Value) where
  mutual
    head : W.Head → W.Head
    head (W.scalar (neutral i)) = fst (freeze (σ i))
    head (W.scalar (other xs i)) = fst (freeze (restrict xs (σ i)))
    head (W.scalar x) = W.scalar x
    head (W.function t θ) = W.function t (bindings θ)
    head (W.case′ s a) = W.case′ s (arg′ a)
    head (W.record′ k a b) = W.record′ k (arg′ a) (arg′ b)

    arg′ : W.Arg → W.Arg
    arg′ (W.now h) = W.now (head h)
    arg′ (W.delay t θ) = W.delay t (bindings θ)

    bindings : W.Bindings → W.Bindings
    bindings [] = []
    bindings (a ∷ θ) = arg′ a ∷ bindings θ

  -- Forgetting the sources commutes with all the ways to build a
  -- head. A delay becomes an ordinary demand via the same simulation.
  mutual
    forget-head : HeadAt (sourced σ) v a → Represents v (head a)
    forget-head (other′ {xs} {i}) = snd (freeze (restrict xs (σ i)))
    forget-head (slot {i}) = snd (freeze (σ i))
    forget-head num = num
    forget-head bit′ = bit′
    forget-head unit′ = unit′
    forget-head empty′ = empty′
    forget-head name = name
    forget-head (pair′ x y) = pair′ (forget-arg x) (forget-arg y)
    forget-head (tag′ x) = tag′ (forget-arg x)
    forget-head (lambda e) = lambda (forget-env e)

    forget-arg : ArgAt (sourced σ) v l → Available v (arg′ l)
    forget-arg (present h) = later W.ready (forget-head h)
    forget-arg (delayed d e) = suspend (simulate (complete d) (forget-env e))

    forget-env : EnvAt (sourced σ) ρ θ → Aligned ρ (bindings θ)
    forget-env nil′ = nil′
    forget-env (push l xs) = push (forget-arg l) (forget-env xs)
