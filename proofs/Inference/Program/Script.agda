{-# OPTIONS --safe --without-K #-}

-- A single tree records both ways a body request can continue. An
-- observation keeps the result as well as all permissions and commits.
open import Foundation
open import Arithmetic.Natural using (_≤_; bottom; rise)
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Evidence.Decision using (hit-injective; miss≠hit)

module Inference.Program.Script (m : ℕ) where

open Language (Fin m)
open import Inference.Program.HeadSyntax (Fin m) using (Arg; Event; Head; module Aliases)
open BodyMap (Fin m)

-- Construct the next lookup before supplying any body. In particular
-- waiting for a neutral and running out of credit have different
-- outcomes. Only the former determines the entire observation.
data Script (X : Set) : Set where
  give : X → Script X
  request : Fin m → (Term → Script X) → Script X → Script X
  committed : ℕ → Script X → Script X
  held : Arg → Script X
  waiting cutoff : Script X

private
  variable
    A B : Set
    f : Fin m
    δ ε table : Bodies
    b : Bool
    i : ℕ

-- A test needs its scrutinee's head. A let or a capture can also
-- retain the residual application for a later request. Neither can
-- recover from running out of credit.
handle : Script A → (A → Script B) → (Arg → Script B) → Script B → Script B
handle (give a) k _ _ = k a
handle (request f t u) k r h = request f (λ b → handle (t b) k r h) (handle u k r h)
handle (committed i s) k r h = committed i (handle s k r h)
handle (held a) _ r _ = r a
handle waiting _ _ h = h
handle cutoff _ _ _ = cutoff

_>>=_ : Script A → (A → Script B) → Script B
s >>= k = handle s k held waiting

-- Increasing the allowance can fill in a cutoff anywhere inside
-- the script, including after any number of denied requests.
infix 4 _⊑_
data _⊑_ {X : Set} : Script X → Script X → Set where
  more-time : ∀ {u} → cutoff ⊑ u
  returned : ∀ {x} → give x ⊑ give x
  deferred : ∀ {x} → held x ⊑ held x
  stuck : waiting ⊑ waiting
  record-row : ∀ {s t} → s ⊑ t → committed i s ⊑ committed i t
  both-ways : ∀ {k l s t} → (∀ v → k v ⊑ l v) → s ⊑ t → request f k s ⊑ request f l t

reflexive : ∀ (s : Script A) → s ⊑ s
reflexive cutoff = more-time
reflexive (give _) = returned
reflexive (held _) = deferred
reflexive waiting = stuck
reflexive (committed _ s) = record-row (reflexive s)
reflexive (request _ k s) = both-ways (λ v → reflexive (k v)) (reflexive s)

handled : ∀ {s t : Script A} {k l : A → Script B} {h j : Arg → Script B} {u v} →
  s ⊑ t → (∀ x → k x ⊑ l x) → (∀ x → h x ⊑ j x) → u ⊑ v →
  handle s k h u ⊑ handle t l j v
handled more-time _ _ _ = more-time
handled returned k _ _ = k _
handled deferred _ h _ = h _
handled stuck _ _ v = v
handled (record-row p) k h v = record-row (handled p k h v)
handled (both-ways a p) k h v = both-ways (λ x → handled (a x) k h v) (handled p k h v)

sequence : ∀ {s t : Script A} {k l : A → Script B} → s ⊑ t → (∀ x → k x ⊑ l x) →
  (s >>= k) ⊑ (t >>= l)
sequence e k = handled e k (λ _ → deferred) stuck

Log = List Event

data Reply (X : Set) : Set where
  answer : X → Reply X
  paused : Arg → Reply X
  blocked : Reply X

unaliased : Reply Head → Reply Head
unaliased (answer v) = answer (Aliases.head v)
unaliased (paused l) = paused (Aliases.argument l)
unaliased blocked = blocked

Report : Set → Set
Report X = Log × Reply X

private
  push : Event → Choice (Report A) → Choice (Report A)
  push e zs = then-match zs λ { (xs , a) → hit (e ∷ xs , a) }

-- A denial follows the residual continuation. A cutoff contributes
-- no observation, even if several events have already happened.
read : Bodies → Script A → Choice (Report A)
read δ cutoff = miss
read δ waiting = hit ([] , blocked)
read δ (held l) = hit ([] , paused l)
read δ (give a) = hit ([] , answer a)
read δ (committed i s) = push (inr i) (read δ s)
read δ (request f k u) with δ f
... | hit t = push (inl (f , true)) (read δ (k t))
... | miss = push (inl (f , false)) (read δ u)

-- Interpret scripts by a postcondition on completed replies. No
-- assumption is made about the trace or whether all requests succeed.
module Safety (δ : Bodies) where
  Post : Set → Set₁
  Post X = Reply X → Set

  Valid : (s : Script A) → Post A → Set
  Valid cutoff _ = ⊤
  Valid (give x) P = P (answer x)
  Valid (held l) P = P (paused l)
  Valid waiting P = P blocked
  Valid (committed _ s) P = Valid s P
  Valid (request f k r) P with δ f
  ... | hit t = Valid (k t) P
  ... | miss = Valid r P

  accepts : ∀ (s : Script A) P {log r} → Valid s P → read δ s ≡ hit (log , r) → P r
  accepts (give _) _ v refl = v
  accepts (held _) _ v refl = v
  accepts waiting _ v refl = v
  accepts (committed _ s) P v e with read δ s in q | e
  ... | miss | ()
  ... | hit _ | refl = accepts s P v q
  accepts (request f k r) P v e with δ f
  ... | hit t with read δ (k t) in q | e
  ...   | miss | ()
  ...   | hit _ | refl = accepts (k t) P v q
  accepts (request f k r) P v e | miss with read δ r in q | e
  ... | miss | ()
  ... | hit _ | refl = accepts r P v q

  handle-ok : ∀ (s : Script A) (k : A → Script B) r w P Q →
    Valid s P → (∀ x → P (answer x) → Valid (k x) Q) →
    (∀ l → P (paused l) → Valid (r l) Q) → (P blocked → Valid w Q) →
    Valid (handle s k r w) Q
  handle-ok cutoff _ _ _ _ _ _ _ _ _ = tt
  handle-ok (give _) _ _ _ _ _ v a _ _ = a _ v
  handle-ok (held _) _ _ _ _ _ v _ h _ = h _ v
  handle-ok waiting _ _ _ _ _ v _ _ b = b v
  handle-ok (committed _ s) k r w P Q v a h b = handle-ok s k r w P Q v a h b
  handle-ok (request f c u) k r w P Q v a h b with δ f
  ... | hit t = handle-ok (c t) k r w P Q v a h b
  ... | miss = handle-ok u k r w P Q v a h b

  relax : ∀ (P Q : Post A) → (∀ r → P r → Q r) → ∀ s → Valid s P → Valid s Q
  relax P Q h cutoff _ = tt
  relax P Q h (give _) v = h _ v
  relax P Q h (held _) v = h _ v
  relax P Q h waiting v = h _ v
  relax P Q h (committed _ s) v = relax P Q h s v
  relax P Q h (request f k r) v with δ f
  ... | hit t = relax P Q h (k t) v
  ... | miss = relax P Q h r v

  -- Probing for another head can add requests but cannot replace
  -- a residual when both successful and blocked probes discard it.
  discard-ok : ∀ (s : Script A) (t : Script B) Q → Valid t Q →
    Valid (handle s (λ _ → t) (λ _ → t) t) Q
  discard-ok cutoff _ _ _ = tt
  discard-ok (give _) _ _ v = v
  discard-ok (held _) _ _ v = v
  discard-ok waiting _ _ v = v
  discard-ok (committed _ s) t Q v = discard-ok s t Q v
  discard-ok (request f k r) t Q v with δ f
  ... | hit x = discard-ok (k x) t Q v
  ... | miss = discard-ok r t Q v

-- Pointwise agreement only on names actually consulted. A denial
-- matters too: granting that body can change the rest of the run.
SameOn : Bodies → Bodies → Log → Set
SameOn δ ε xs = ∀ {f b} → At (inl (f , b)) xs → δ f ≡ ε f

-- Concrete programs can discharge SameOn by comparing just the
-- sequence of body answers at these positions. A request denied by
-- both sides contributes miss, regardless of their definitions.
answers : Bodies → Log → List (Choice Term)
answers δ [] = []
answers δ (inl (f , _) ∷ xs) = δ f ∷ answers δ xs
answers δ (inr _ ∷ xs) = answers δ xs

consulted : ∀ xs → answers δ xs ≡ answers ε xs → SameOn δ ε xs
consulted [] _ ()
consulted (inr _ ∷ xs) e (there p) = consulted xs e p
consulted (inl _ ∷ xs) e here = cong (λ { [] → miss ; (x ∷ _) → x }) e
consulted (inl _ ∷ xs) e (there p) = consulted xs (cong (λ { [] → [] ; (_ ∷ ys) → ys }) e) p

same-answers : ∀ xs → SameOn δ ε xs → answers δ xs ≡ answers ε xs
same-answers [] _ = refl
same-answers (inr _ ∷ xs) h = same-answers xs (h ∘ there)
same-answers (inl _ ∷ xs) h = cong₂ _∷_ (h here) (same-answers xs (h ∘ there))

stable : ∀ {s t : Script A} {xs a} → s ⊑ t → read δ s ≡ hit (xs , a) →
  SameOn δ ε xs → read ε t ≡ hit (xs , a)
stable more-time () _
stable returned refl _ = refl
stable deferred refl _ = refl
stable stuck refl _ = refl
stable {δ = δ} (record-row {s = s} v) p ok with read δ s in q | p
... | miss | ()
... | hit (xs , a) | refl rewrite stable v q (ok ∘ there) = refl
stable {δ = δ} {ε} (both-ways {f = f} {k} {s = s} h v) p ok with δ f in e
... | hit t with read δ (k t) in q | p
...   | miss | ()
...   | hit (xs , a) | refl rewrite trans (sym (ok here)) e | stable (h t) q (ok ∘ there) = refl
stable {δ = δ} {ε} (both-ways {f = f} {k} {s = s} h v) p ok | miss with read δ s in q | p
... | miss | ()
... | hit (xs , a) | refl rewrite trans (sym (ok here)) e | stable v q (ok ∘ there) = refl

-- With genuine lookups, the signed log also determines these answers.
-- Thus agreement on consulted names is necessary for the same log,
-- even when both clients can return the same value by different paths.
private
  decision : Bodies → Fin m → Bool → Choice Term
  decision b f true = b f
  decision _ _ false = miss

  recorded : δ ⊆ table → (s : Script A) → ∀ {xs a} → read δ s ≡ hit (xs , a) →
    ∀ {f b} → At (inl (f , b)) xs → δ f ≡ decision table f b
  recorded _ (give _) refl ()
  recorded _ waiting refl ()
  recorded _ (held _) refl ()
  recorded {δ = δ} ok (committed i s) p j with read δ s in q | p
  ... | miss | ()
  ... | hit _ | refl with j
  ...   | there z = recorded ok s q z
  recorded {δ = δ} ok (request f k z) p j with δ f in e
  ... | hit t with read δ (k t) in q | p
  ...   | miss | ()
  ...   | hit _ | refl with j
  ...     | here = trans e (sym (ok f e))
  ...     | there i = recorded ok (k t) q i
  recorded {δ = δ} ok (request f k z) p j | miss with read δ z in q | p
  ... | miss | ()
  ... | hit _ | refl with j
  ...   | here = e
  ...   | there i = recorded ok z q i

required : δ ⊆ table → ε ⊆ table → (s : Script A) (t : Script B) →
  ∀ {xs a b} → read δ s ≡ hit (xs , a) → read ε t ≡ hit (xs , b) → SameOn δ ε xs
required d e s t h k i = trans (recorded d s h i) (sym (recorded e t k i))

-- The entire open observation is invariant under replacement of
-- hidden bodies. No termination or groundness premise is needed.
unchanged : ∀ δ ε → δ ⊆ ε → ε ⊆ δ → (s : Script A) → read δ s ≡ read ε s
unchanged δ ε i j (give _) = refl
unchanged δ ε i j cutoff = refl
unchanged δ ε i j waiting = refl
unchanged δ ε i j (held _) = refl
unchanged δ ε i j (committed k s) = cong (push (inr k)) (unchanged δ ε i j s)
unchanged δ ε i j (request f k z) with δ f in p | ε f in q
... | miss | miss = cong (push (inl (f , false))) (unchanged δ ε i j z)
... | miss | hit t = abort (miss≠hit (trans (sym p) (j f q)))
... | hit t | miss = abort (miss≠hit (trans (sym q) (i f p)))
... | hit t | hit u with hit-injective (trans (sym q) (i f p))
...   | refl = cong (push (inl (f , true))) (unchanged δ ε i j (k t))

-- Build a single step out of recursive queries. Its interpretation
-- is monotone in every query by construction. This keeps the clock
-- proof independent of the grammar for terms, guards and fields.
module Layer (Task : Set → Set₁) where
  Driver = ∀ {X : Set} → Task X → Script X
  Refines : Driver → Driver → Set₁
  Refines s t = ∀ {X} (q : Task X) → s q ⊑ t q

  record Step (X : Set) : Set₁ where
    constructor step
    field
      build : Driver → Script X
      respects : ∀ {s t : Driver} → Refines s t → build s ⊑ build t
  open Step

  constant : Script A → Step A
  constant a = step (λ _ → a) (λ _ → reflexive a)

  sub : Task A → Step A
  sub q = step (λ s → s q) (λ h → h q)

  map′ : (f : Script A → Script B) → (∀ {s t} → s ⊑ t → f s ⊑ f t) → Step A → Step B
  map′ f h x = step (λ s → f (build x s)) (λ k → h (respects x k))

  consult : Fin m → (Term → Step A) → Arg → Step A
  consult f k l = step (λ s → request f (λ t → build (k t) s) (held l))
    (λ h → both-ways (λ t → respects (k t) h) deferred)

  on-result : Step A → (A → Step B) → (Arg → Script B) → Script B → Step B
  on-result a k r u = step (λ s → handle (build a s) (λ v → build (k v) s) r u)
    (λ h → handled (respects a h) (λ v → respects (k v) h) (λ l → reflexive (r l)) (reflexive u))

  _then′_ : Step A → (A → Step B) → Step B
  a then′ k = on-result a k held waiting

  module Search (expand : ∀ {X} → Task X → Step X) where
    run : ℕ → Driver
    run zero _ = cutoff
    run (suc n) q = build (expand q) (run n)

    grows : ∀ {d e} → d ≤ e → Refines (run d) (run e)
    grows bottom _ = more-time
    grows (rise h) q = respects (expand q) (grows h)
