{-# OPTIONS --safe --without-K #-}

-- A client can finish even after it has asked for a private body.
-- Relate each of its replies, including saved residuals, to a strict
-- execution of the same term. No successful lookup is assumed.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
import Inference.Program.Machine as Machine
import Inference.Program.Transparency as T
import Evidence.Matrix as M

module Inference.Program.ClientSound {m : ℕ} (D : Language.Program (Fin m))
  (δ : T.Bodies D)
  (genuine : T._⊆_ D δ (Machine.transparent D))
  (σ : ℕ → Language.Value (Fin m)) where

open Language (Fin m)
open import Inference.Program.Machine D
open import Inference.Program.Readback (Fin m) using (Data)
open import Inference.Program.Continuation D using (resume-run; detach)
open import Inference.Program.Match (Fin m) renaming (blocked to undecided)
open import Inference.Program.Script m
open Safety δ
open import Inference.Program.ClientHead m hiding (inspect; second; remaining)
import Inference.Program.ClientHead m as C
import Inference.Program.Demand D as W
import Inference.Program.Simulation D as S
private
  mode = S.sourced σ
  module I = S.Instantiate σ
open S using ( HeadAt; ArgAt; EnvAt; nil′; push; present; delayed)

private
  variable
    ρ ξ : Env
    θ φ : W.Bindings
    t : Term
    x y v w : Value
    u : W.Head
    l h : W.Arg
    o : Result
    j : Job
    B : Set
    p : Pattern
    gs : Tests
    r : Retry
    r′ : W.Retry

  -- The only permitted stop for an expression is the expression
  -- itself (or a residual with the same value). A pending pattern
  -- or projection may block the enclosing elimination.
  Returns : Set → Value → Post W.Head
  Returns _ v (answer u) = HeadAt mode v u
  Returns _ v (paused l) = ArgAt mode v l
  Returns P _ blocked = P

  Test : {A : Set} → (A → Set) → Post A
  Test P (answer a) = P a
  Test _ (paused _) = ⊥
  Test _ blocked = ⊤

  data Same : Result → W.Outcome → Set where
    refused : Same failed W.reject
    captured : EnvAt mode ρ θ → Same (found ρ) (W.accept θ)

  Check : Result → Post W.Outcome
  Check o = Test (Same o)

  Taken : Result → Set
  Taken undecided = ⊥
  Taken _ = ⊤

  literal-ok : ∀ b → Same (literal-result b) (W.literal b)
  literal-ok false = refused
  literal-ok true = captured nil′

  except-ok : ∀ xs i j → Valid (C.residual xs i) (Check (probe (number i) (restrict xs (σ j))))
  except-ok xs i j with M.present i xs | Change.stable σ (number i) (other xs j)
  ... | yes _ | h = subst (λ o → Same o W.reject) (sym h) refused
  ... | no _ | _ = tt

  Fields : Value → Value → W.Arg × W.Arg → Set
  Fields x y (a , b) = ArgAt mode x a × ArgAt mode y b

  test-then : ∀ {A : Set} (s : Script A) (k : A → Script B) P Q →
    Valid s (Test P) → (∀ x → P x → Valid (k x) (Test Q)) → Valid (s >>= k) (Test Q)
  test-then s k P Q h g = handle-ok s k held waiting (Test P) (Test Q) h g (λ _ ()) id

  saved : ∀ (s : Script W.Head) (k : W.Arg → Script B) x Q →
    Valid s (Returns ⊥ x) → (∀ l → ArgAt mode x l → Valid (k l) Q) → Valid (save s >>= k) Q
  saved s k x Q h f = handle-ok (save s) k held waiting P Q ok f (λ _ ()) abort
    where
      P : Post W.Arg
      P (answer a) = ArgAt mode x a
      P _ = ⊥
      ok = handle-ok s (give ∘ W.now) give waiting (Returns ⊥ x) P h
        (λ _ → present) (λ _ → id) id

  Exec : Job → Value → Set
  Exec j v = (j ▷ []) ↝ (return v ▷ [])

  split : ∀ j k → (j ▷ k) ↝ (return v ▷ []) →
    Σ Value λ u → Runs j u × ((return u ▷ k) ↝ (return v ▷ []))
  split j k d with detach (j ▷ []) k (_ , d)
  ... | u , e = u , resume-run e , suffix (resume-run e k stop) d

  data RetryAt : Retry → W.Retry → Set where
    again : ∀ {i bs} → ArgAt mode x l → EnvAt mode ρ θ →
      RetryAt (retry x ρ i bs) (W.restart l θ bs)

  lookup : ∀ i → at i ρ ≡ hit v → EnvAt mode ρ θ →
    Σ W.Arg λ a → (at i θ ≡ hit a) × ArgAt mode v a
  lookup zero () nil′
  lookup (suc _) () nil′
  lookup zero refl (push l _) = _ , refl , l
  lookup (suc i) p (push _ xs) = lookup i p xs

  -- Each field of this invariant is a query to the single client
  -- interpreter. In particular, testing a column can recursively
  -- demand a closure, another match or the result of a recursive call.
  record Sound (n : ℕ) : Set where
    field
      force-ok : ArgAt mode x l → Valid (evaluate n 0 (W.force l)) (Returns ⊥ x)
      apply-ok : HeadAt mode x u → ArgAt mode y l → Exec (apply x y) v →
        Valid (evaluate n 0 (W.apply u l)) (Returns ⊥ v)
      select-ok : ∀ i → RetryAt r r′ → Exec (select r) v →
        Valid (evaluate n i (W.select r′)) (Returns ⊤ v)
      guard-ok : ∀ i → RetryAt r r′ → EnvAt mode ρ θ → Exec (guards r gs t ρ) v →
        Valid (evaluate n i (W.guards r′ gs t θ)) (Returns ⊤ v)
      test-ok : ∀ p → ArgAt mode x l → Taken (probe p x) →
        Valid (test-arg n p l) (Check (probe p x))
      column-ok : ∀ p → ArgAt mode x l → Taken (probe p x) →
        Valid (column′ n p l) (Check (probe p x))
      route-ok : ∀ {dir} → Columns.Picks dir x y v w → ArgAt mode x l → ArgAt mode y h →
        Valid (route n dir l h) (Test (Fields v w))

    run-ok : EnvAt mode ρ θ → Exec (run t ρ) v → Valid (evaluate n 0 (W.run t θ)) (Returns ⊥ v)
    run-ok e d = force-ok (delayed (resume-run d) e)

  module Next (n : ℕ) (ih : Sound n) where
    open Sound ih

    -- Discard a blocked projection *as a projection*. A private
    -- tail of a tuple cannot stand in for the result of the match.
    locate-ok : ∀ {dir} → Columns.Picks dir x y v w → ArgAt mode x l → ArgAt mode y h →
      Valid (route (suc n) dir l h) (Test (Fields v w))
    locate-ok Columns.head a b = a , b
    locate-ok Columns.tail a b = b , a
    locate-ok {x = x} {v = v} {l = l} {h} (Columns.deep {o} {y} {z} {r = w} d) a b =
      handle-ok (evaluate n 0 (W.force h)) (descend′ n o l) (λ _ → waiting) waiting
        (Returns ⊥ (pack tuple y z)) (Test (Fields v (pack tuple x w))) (force-ok b)
        (λ { (W.scalar _) _ → tt
           ; _ (S.pair′ {l = g} {h = j} f k) →
          test-then (route n o g j) (rebuild l) (Fields v w) (Fields v (pack tuple x w))
            (route-ok d f k) (λ { _ (c , e) → c , present (S.pair′ a e) }) })
        (λ _ _ → tt) abort

    first-taken : ∀ i j → Taken (combine i j) → Taken i
    first-taken undecided _ ()
    first-taken failed _ _ = tt
    first-taken (found _) _ _ = tt

    second-taken : ∀ ρ j → Taken (combine (found ρ) j) → Taken j
    second-taken _ undecided ()
    second-taken _ failed _ = tt
    second-taken _ (found _) _ = tt

    extend-ok : ∀ {z} → EnvAt mode ρ θ → Same o z →
      Same (combine (found ρ) o) (W.extend θ z)
    extend-ok a refused = refused
    extend-ok a (captured b) = captured (S.append a b)

    rest-ok : ∀ q i → ArgAt mode y h → Taken (combine i (probe q y)) →
      ∀ a → Same i a → Valid (C.second (column′ n q h) a) (Check (combine i (probe q y)))
    rest-ok _ _ _ _ _ refused = refused
    rest-ok {y = y} {h} q (found xs) b d (W.accept ys) (captured e) =
      test-then (column′ n q h) (λ r → give (W.extend ys r)) (Same (probe q y))
        (Same (combine (found xs) (probe q y))) (column-ok q b (second-taken xs (probe q y) d))
        (λ _ → extend-ok e)

    columns-ok : ∀ p q → ArgAt mode x l → ArgAt mode y h →
      Taken (combine (probe p x) (probe q y)) →
      Valid (columns n p q (l , h)) (Check (combine (probe p x) (probe q y)))
    columns-ok {x} {l} {y} {h} p q a b d =
      test-then (column′ n p l) (C.second (column′ n q h)) (Same (probe p x))
        (Same (combine (probe p x) (probe q y))) (column-ok p a (first-taken _ (probe q y) d))
        (rest-ok q (probe p x) b d)

    field-ok : ∀ p → ArgAt mode x l → Taken (probe p x) →
      Valid (column′ (suc n) p l) (Check (probe p x))
    field-ok p a d with W.omitted? p
    ... | yes refl = captured nil′
    field-ok {x} {l} p a d | no _ =
      saved (evaluate n 0 (W.force l)) (test-arg n p) x (Check (probe p x)) (force-ok a)
        (λ _ b → test-ok p b d)

    same-side-ok : ∀ k s → Valid s (Check o) → Valid (same-side k k s) (Check o)
    same-side-ok left _ d = d
    same-side-ok right _ d = d

    same-kind-ok : ∀ k s → Valid s (Check o) → Valid (same-kind k k s) (Check o)
    same-kind-ok tuple _ d = d
    same-kind-ok item _ d = d

    attempt-ok : ∀ p → ArgAt mode x l → Taken (probe p x) →
      Valid (test-arg (suc n) p l) (Check (probe p x))
    attempt-ok {x} {l} p a d with view p l | a
    ... | unknown | _ = tt
    ... | annotation {p = q} | h = test-ok q h d
    ... | skip | _ = captured nil′
    ... | keep | h = captured (push h nil′)
    ... | numeric {i} {j} | present S.num = literal-ok (M.matches (M.int i) j)
    ... | outside {i} {xs} {j} | present S.other′ = except-ok xs i j
    ... | boolean {b} {c} | present S.bit′ = literal-ok (M.matches (M.bool b) c)
    ... | nil-view | present S.empty′ = captured nil′
    ... | item-view | present (S.pair′ _ _) = refused
    ... | no-item | present S.empty′ = refused
    ... | side-view {i} {j} {q} {l} | present (S.tag′ {x = y} g)
      with inspect (tag i q) (wrap j y)
    ...   | unseen = abort d
    ...   | wrong-left = refused
    ...   | wrong-right = refused
    ...   | unwrap {s} = same-side-ok {o = probe q y} s (column′ n q l) (column-ok q g d)
    attempt-ok ._ ._ d | pair-view {dir} {k} {j} {p} {q} {a} {b}
      | present (S.pair′ {x = y} {y = z} u v) with inspect (ordered dir k p q) (pack j y z)
    ...   | unseen = abort d
    ...   | members with Columns.pick dir y z
    ...     | miss = abort d
    ...     | hit (i , j , h) =
      let o = combine (probe p i) (probe q j) in
      same-kind-ok {o} k (route n dir a b >>= columns n p q)
        (test-then (route n dir a b) (columns n p q) (Fields i j) (Same o) (route-ok h u v)
          (λ { _ (f , g) → columns-ok p q f g d }))

    -- Both the initial test and every subsequent guard use this
    -- dispatch. A refusal retries with the *unextended* environment.
    taken : ∀ r gs t ρ {a} o → branch r gs t ρ [] o ≡ hit a → Taken o
    taken _ _ _ _ failed _ = tt
    taken _ _ _ _ (found _) _ = tt

    branch-ok : ∀ i → RetryAt r r′ → EnvAt mode ρ θ → ∀ gs t {a} →
      branch r gs t ρ [] o ≡ hit a → a ↝ (return v ▷ []) →
      ∀ z → Same o z → Valid (evaluate n (W.next i z) (W.choose r′ gs t θ z)) (Returns ⊤ v)
    branch-ok i b e gs t h d _ refused with h
    ... | refl = select-ok (suc i) b d
    branch-ok i b e gs t h d _ (captured l) with h
    ... | refl = guard-ok i b (S.append l e) d

    choose-ok : ∀ i p → RetryAt r r′ → EnvAt mode ρ θ → ∀ gs t {a} →
      branch r gs t ρ [] (probe p x) ≡ hit a → a ↝ (return v ▷ []) →
      ∀ l → ArgAt mode x l →
      Valid (test-arg n p l >>= λ z → evaluate n (W.next i z) (W.choose r′ gs t θ z)) (Returns ⊤ v)
    choose-ok {r} {r′} {ρ} {θ} {x} {v} i p b e gs t h d l g =
      handle-ok (test-arg n p l) (λ z → evaluate n (W.next i z) (W.choose r′ gs t θ z)) held waiting
        (Check (probe p x)) (Returns ⊤ v) (test-ok p g (taken r gs t ρ (probe p x) h))
        (branch-ok {o = probe p x} i b e gs t h d) (λ _ ()) id

    row-ok : ∀ i → RetryAt r r′ → Exec (select r) v →
      Valid (evaluate (suc n) i (W.select r′)) (Returns ⊤ v)
    row-ok i (again {bs = end} _ _) (move () _)
    row-ok i (again {bs = arm p gs t bs} g e) (move h d) =
      choose-ok i p (again g e) e gs t h d _ g

    guards-ok : ∀ i → RetryAt r r′ → EnvAt mode ρ θ → Exec (guards r gs t ρ) v →
      Valid (evaluate (suc n) i (W.guards r′ gs t θ)) (Returns ⊤ v)
    guards-ok {r = r} {r′} {ρ} {θ} {done} {t} {v} i b e (move refl d) =
      handle-done (evaluate n 0 (W.run t θ)) (run-ok e d)
      where
        handle-done : ∀ s → Valid s (Returns ⊥ v) → Valid s (Returns ⊤ v)
        handle-done = relax (Returns ⊥ v) (Returns ⊤ v)
          (λ { (answer _) → id ; (paused _) → id ; blocked → abort })
    guards-ok {r = r} {r′} {ρ} {θ} {check p x gs} {t} {v} i b e (move refl d)
      with split (run x ρ) (guard r p gs t ρ ∷ []) d
    ... | y , q , move h c =
      saved (evaluate n 0 (W.run x θ))
        (λ a → test-arg n p a >>= λ z → evaluate n (W.next i z) (W.choose r′ gs t θ z))
        y (Returns ⊤ v) (force-ok (delayed q e)) (choose-ok i p b e gs t h c)

    -- Calling a private global or applying a suspended function
    -- stores a term with the same strict continuation. In particular
    -- no argument can be dropped from a curried application.
    pending : ∀ {g} → ArgAt mode x g → ArgAt mode y l → Exec (apply x y) v →
      Valid (pending-call l g) (Returns ⊥ v)
    pending f a d = delayed (λ k z → move refl (move refl (move refl (move refl (move refl
      (resume-run d k z)))))) (push f (push a nil′))

    not-callable : ∀ xs x → Exec (apply (restrict xs x) y) v → ⊥
    not-callable xs (lit j) d with M.present j xs
    ... | yes _ with d
    ...   | move () _
    not-callable xs (lit j) d | no _ with d
    ... | move () _
    not-callable _ (neutral _) (move () _)
    not-callable _ (other _ _) (move () _)
    not-callable _ (flag _) (move () _)
    not-callable _ one (move () _)
    not-callable _ none (move () _)
    not-callable _ (closure _ _) (move () _)
    not-callable _ (pack _ _ _) (move () _)
    not-callable _ (wrap _ _) (move () _)
    not-callable _ (global _) (move () _)

    call-ok : HeadAt mode x u → ArgAt mode y l → Exec (apply x y) v →
      Valid (evaluate (suc n) 0 (W.apply u l)) (Returns ⊥ v)
    call-ok (S.lambda h) a (move refl d) = run-ok (push a h) d
    call-ok (S.name {f}) a d@(move refl q) with δ f in e
    ... | miss = delayed (λ k z → move refl (move refl (move refl (move refl (move refl
      (resume-run d k z)))))) (push a nil′)
    ... | hit t with genuine f e
    ...   | refl = run-ok (push a nil′) q
    call-ok (S.other′ {xs} {i}) _ d = abort (not-callable xs (σ i) d)
    call-ok S.slot a d = pending (present S.slot) a d
    call-ok S.num _ (move () _)
    call-ok S.bit′ _ (move () _)
    call-ok S.unit′ _ (move () _)
    call-ok S.empty′ _ (move () _)
    call-ok (S.tag′ _) _ (move () _)
    call-ok (S.pair′ _ _) _ (move () _)

    produced : HeadAt mode x u → Exec (return x) v → HeadAt mode v u
    produced h stop = h
    produced _ (move () _)

    term-ok : ∀ t → EnvAt mode ρ θ → Exec (run t ρ) v →
      Valid (evaluate (suc n) 0 (W.run t θ)) (Returns ⊥ v)
    term-ok {ρ} (var i) e (move h d) with at i ρ in q
    ... | hit x with h | d
    ...   | refl | move () _
    ...   | refl | stop with lookup i q e
    ...     | a , eq , g rewrite eq = force-ok g
    term-ok (integer _) _ (move refl d) = produced S.num d
    term-ok (bit _) _ (move refl d) = produced S.bit′ d
    term-ok sole _ (move refl d) = produced S.unit′ d
    term-ok (nil _) _ (move refl d) = produced S.empty′ d
    term-ok (lam _ _) e (move refl d) = produced (S.lambda e) d
    term-ok (entry _) _ (move refl d) = produced S.name d
    term-ok {ρ} (put k x y) e (move refl d) with split (run x ρ) (first k y ρ ∷ []) d
    ... | a , p , move refl c with split (run y ρ) (second k a ∷ []) c
    ...   | b , q , move refl c = produced (S.pair′ (delayed p e) (delayed q e)) c
    term-ok {ρ} (inject s _ x) e (move refl d) with split (run x ρ) (side s ∷ []) d
    ... | a , p , move refl c = produced (S.tag′ (delayed p e)) c
    term-ok {ρ} (grow _ _ s x) e (move refl d) with split (run x ρ) (side s ∷ []) d
    ... | a , p , move refl c = produced (S.tag′ (delayed p e)) c
    term-ok {ρ} {θ} {v} (app t x) e (move refl d) with split (run t ρ) (fun x ρ ∷ []) d
    ... | a , p , move refl c with split (run x ρ) (arg a ∷ []) c
    ...   | b , q , move refl z =
      let l = W.delay x θ in
      handle-ok (evaluate n 0 (W.run t θ)) (λ g → evaluate n 0 (W.apply g l)) (pending-call l) waiting
        (Returns ⊥ a) (Returns ⊥ v) (force-ok (delayed p e))
        (λ _ f → apply-ok f (delayed q e) z) (λ _ f → pending f (delayed q e) z) id
    term-ok (invoke f []) e d@(move refl (move refl q)) with δ f in u
    ... | miss = delayed (resume-run (move refl (move refl q))) nil′
    ... | hit t with genuine f u
    ...   | refl = run-ok nil′ q
    term-ok (invoke _ (_ ∷ _)) e (move refl d) = run-ok e d
    term-ok {ρ} {θ} {v} (let-in x t) e (move refl d) with split (run x ρ) (let-body t ρ ∷ []) d
    ... | a , p , move refl c =
      saved (evaluate n 0 (W.run x θ)) (λ l → evaluate n 0 (W.run t (l ∷ θ))) a (Returns ⊥ v)
        (force-ok (delayed p e)) (λ _ g → run-ok (push g e) c)
    term-ok {ρ} {θ} {v} (match x bs) e d@(move refl q) with split (run x ρ) (cases bs ρ ∷ []) q
    ... | a , p , move refl c =
      let s = evaluate n 0 (W.run x θ)
          k = λ l → evaluate n 0 (W.select (W.restart l θ bs))
          ok = saved s k a (Returns ⊤ v) (force-ok (delayed p e))
            (λ _ g → select-ok 0 (again g e) c)
      in handle-ok (save s >>= k) give held (held (W.delay (match x bs) θ))
        (Returns ⊤ v) (Returns ⊥ v) ok (λ _ → id) (λ _ → id) (λ _ → delayed (resume-run d) e)

    force′ : ArgAt mode x l → Valid (evaluate (suc n) 0 (W.force l)) (Returns ⊥ x)
    force′ (present h) = h
    force′ (delayed r e) = term-ok _ e (complete r)

    next : Sound (suc n)
    next = record
      { force-ok = force′
      ; apply-ok = call-ok
      ; select-ok = row-ok
      ; guard-ok = guards-ok
      ; test-ok = attempt-ok
      ; column-ok = field-ok
      ; route-ok = locate-ok
      }

  sound : ∀ n → Sound n
  sound zero = record
    { force-ok = λ _ → tt
    ; apply-ok = λ _ _ _ → tt
    ; select-ok = λ _ _ _ → tt
    ; guard-ok = λ _ _ _ _ → tt
    ; test-ok = λ _ _ _ → tt
    ; column-ok = λ _ _ _ → tt
    ; route-ok = λ _ _ _ → tt
    }
  sound (suc n) = Next.next n (sound n)

  preserve : ∀ n l → ArgAt mode v l → Valid (probe-fallback n l) (Returns ⊥ v)
  preserve {v} n l h with fallback l
  ... | miss = h
  ... | hit (t , θ) = discard-ok (evaluate n 0 (W.run t θ)) (held l) (Returns ⊥ v) h

  at-head-ok : ∀ n t → EnvAt mode ρ θ → Exec (run t ρ) v →
    Valid (at-head n (W.run t θ)) (Returns ⊥ v)
  at-head-ok {θ = θ} {v} n t e d =
    handle-ok (evaluate n 0 (W.run t θ)) give (probe-fallback n) waiting (Returns ⊥ v)
      (Returns ⊥ v) (Sound.run-ok (sound n) e d) (λ _ → id) (preserve n) id

-- An answer represents the strict value. A pending expression
-- represents the same value on resumption with full visibility.
Denotes : Value → Post W.Head
Denotes v (answer u) = S.Represents v (I.head u)
Denotes v (paused l) = S.Available v (I.arg′ l)
Denotes _ blocked = ⊥

private
  retained : ∀ r → Returns ⊥ v r → Σ W.Arg (ArgAt mode v)
  retained (answer a) h = W.now a , present h
  retained (paused l) h = l , h
  retained blocked ()

  forget : ∀ r → Returns ⊥ v r → Denotes v r
  forget (answer _) = I.forget-head
  forget (paused _) = I.forget-arg
  forget blocked = id

  readback : S.Available v l → Data v → W.Reads (W.force l) v
  readback (S.later p r) = S.materialize (_ , p , r)

-- Keep the source interpretation as well as its consequence for
-- complete demand. It is reusable, including in a different client.
record Saved (v : Value) (reply : Reply W.Head) : Set where
  constructor kept
  field
    source : Returns ⊥ v reply

  denotes : Denotes v reply
  denotes = forget reply source

  argument = fst (retained reply source)
  origin : ArgAt mode v argument
  origin = snd (retained reply source)

  reads : Data v → W.Reads (W.force (I.arg′ argument)) v
  reads = readback (I.forget-arg origin)

  agrees : Data v → W.Reads (W.force (I.arg′ argument)) w → v ≡ w
  agrees d = W.functional (reads d)

-- This needs equality of the complete replies, including every
-- environment and pending argument. A shared shape is insufficient.
determines : ∀ {a b} → a ≡ b → Saved v a → Saved w b → v ≡ w
determines {a = answer _} refl (kept p) (kept q) = S.Source.head σ p q
determines {a = paused _} refl (kept p) (kept q) = S.Source.argument σ p q
determines {a = blocked} refl (kept ()) _

-- Following a variable in a delayed argument uses exactly the binding
-- selected by the strict machine. No body, fuel or data restriction is
-- involved, and the argument itself can be another such suspension.
private
  module A = W.Aliases

  resume : ∀ t → Runs (run t ρ) v → EnvAt mode ρ θ → ArgAt mode v (A.resume t θ)
  resume {ρ} t p e with A.variable? t
  ... | miss = delayed p e
  ... | hit (i , refl) with complete p
  ...   | move h d with at i ρ in q
  ...     | hit x with h | d
  ...       | refl | move () _
  ...       | refl | stop with lookup i q e
  ...         | a , eq , g rewrite eq = g

  mutual
    head : HeadAt mode v u → HeadAt mode v (A.head u)
    head {u = W.scalar _} p = p
    head (S.pair′ l r) = S.pair′ (argument l) (argument r)
    head (S.tag′ a) = S.tag′ (argument a)
    head (S.lambda e) = S.lambda (environment e)

    argument : ArgAt mode v l → ArgAt mode v (A.argument l)
    argument (present h) = present (head h)
    argument (delayed p e) = resume _ p (environment e)

    environment : EnvAt mode ρ θ → EnvAt mode ρ (A.environment θ)
    environment nil′ = nil′
    environment (push a e) = push (argument a) (environment e)

  resolve : ∀ {a} → Saved v a → Saved v (unaliased a)
  resolve {a = answer _} (kept p) = kept (head p)
  resolve {a = paused _} (kept p) = kept (argument p)
  resolve {a = blocked} (kept ())

same-value : ∀ {a b} → unaliased a ≡ unaliased b → Saved v a → Saved w b → v ≡ w
same-value eq p q = determines eq (resolve p) (resolve q)

-- Arbitrary aligned environments allow a continuation to use the
-- very same suspension any number of times. A blocked top-level
-- answer is impossible if this strict run exists.
observes : ∀ n t {log reply} → EnvAt mode ρ θ → Exec (run t ρ) v →
  read δ (at-head n (W.run t θ)) ≡ hit (log , reply) → Saved v reply
observes {θ = θ} {v} n t e d h = kept
  (accepts (at-head n (W.run t θ)) (Returns ⊥ v) (at-head-ok n t e d) h)

-- An observation of an open term only needs a strict run *after*
-- substitution. Its reply can be reused in another program.
after-input : ∀ n ρ t {ξ v a} → Change.env σ ρ ≡ ξ → Exec (run t ξ) v →
  C.observe δ n ρ t ≡ hit a → Saved v (snd a)
after-input n ρ t refl path ok = observes n t (S.prepared σ ρ) path ok
