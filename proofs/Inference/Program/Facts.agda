{-# OPTIONS --safe --without-K #-}

-- Equations for results of tests and pure bindings, indexed by the
-- scope where each subject was evaluated. They change no global
-- reduction rule. A use has to match the suspended computation and
-- be justified at the actual input, including for a later caller.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax

module Inference.Program.Facts {m : ℕ} (D : Language.Program (Fin m)) where

open Language (Fin m) hiding (check)
open import Inference.Program.Machine D
open import Inference.Program.Continuation D using (resume-run; Finishes)
import Inference.Program.Suspension D as Suspend
open import Inference.Program.Factor (Fin m) using (Patch; patch; module Patch; Prior; forced; except-for; respects)
open import Inference.Program.Match (Fin m) using (probe; found)
open import Inference.Program.Refinement (Fin m) using (recover; module Equation)
open import Evidence.Decision using (hit-injective; integer?)
open import Inference.Program.Conversion D using (module Def; within; via; continue)
import Inference.Program.Execution as Exec
open import Inference.Program.Execution D using
  (evaluate; module Goal)
open import Inference.Program.Transparency D using (Access; module Access; unrestricted)
open import Inference.Program.StateEquality D using (state?)
open import Data.Decision using (All; position?; prepend)
import Inference.Program.Substitution D as S
import Inference.Unfolding as U

Assignment = ℕ → Value

-- A deferred computation may resume inside a consumer. A literal
-- assumption can also justify an index comparison at its root, but
-- never chooses which arm that consumer takes.
data Position : Set where
  inside at-root : Position

record Fact : Set where
  constructor equation
  field
    position : Position
    type : Ty
    subject′ : Term
    scope : Env
    result′ : Value

  at-stack : Stack → State
  at-stack k = run subject′ scope ▷ k

  Real : Assignment → Set
  Real σ = Runs (run subject′ (S.env σ scope)) (S.val σ result′)
open Fact

equate = equation inside
assume = equation at-root

reindex : Patch → Fact → Fact
reindex f (equation pos′ a t ξ v) = equation pos′ a t (Patch.env f ξ) (Patch.val f v)

Valid : Assignment → List Fact → Set
Valid σ = All (λ f → Real f σ)

-- A local index can mention either side of a literal test, including
-- the complementary Boolean of an unguarded previous row. Derive the
-- equation from the very run and probe that entered this continuation.
record Premise (h : Prior) (p : Pattern) : Set where
  constructor premise
  field
    add : Term → Env → List Fact → List Fact
    justify : ∀ {σ t ξ fs x xs} → Valid σ fs → Runs (run t (S.env σ ξ)) x →
      respects h x → probe p x ≡ found xs → Valid σ (add t ξ fs)
open Premise

private
  literal : ∀ {h p} a v →
    (∀ {x xs} σ → respects h x → probe p x ≡ found xs → S.val σ v ≡ x) → Premise h p
  literal a v ok = premise (λ t ξ fs → assume a t ξ v ∷ fs) λ {σ} {t} {ξ} valid r permitted e →
    prepend (subst (Runs (run t (S.env σ ξ))) (sym (ok σ permitted e)) r) valid

  fallback : ∀ h p → Premise h p
  fallback (forced b) _ = literal bool (flag b) (λ _ e _ → sym e)
  fallback (except-for _) _ = premise (λ _ _ fs → fs) (λ z _ _ _ → z)

assumption : ∀ h p → Premise h p
assumption h (annotated _ p) = let q = assumption h p in premise (add q) (justify q)
assumption h (test b) = literal bool (flag b) λ {x} _ _ e →
  cong fst (hit-injective (Equation.original (recover (test b) x e) [] []))
assumption h (number i) = literal int (lit i) λ {x} _ _ e →
  cong fst (hit-injective (Equation.original (recover (number i) x e) [] []))
assumption h p = fallback h p

private
  _>>=_ = then-match

  variable
    s t : State
    fs : List Fact
    σ τ : Assignment

-- Fresh captures must preserve equations in the outer scope, even
-- those on a closure containing other suspended variables.
transport : ∀ f {fs} → Patch.Factors f σ τ → Valid σ fs → Valid τ (map (reindex f) fs)
transport f {[]} e h ()
transport f {q ∷ fs} e h here
  rewrite Patch.Under.environment f e (scope q) | Patch.Under.value f e (result′ q) = h here
transport f {q ∷ fs} e h (there p) = transport f {fs} e (λ j → h (there j)) p

rename : ∀ i {fs} → (∀ j → τ (i j) ≡ σ j) → Valid σ fs →
  Valid τ (map (reindex (patch (neutral ∘ i) i)) fs)
rename i {fs} e = transport (patch (neutral ∘ i) i) {fs} (e , e)

private
  evidence : ∀ {P : Set} → Dec P → Choice P
  evidence (yes p) = hit p
  evidence (no _) = miss

  sample : ℕ → ∀ σ f → Choice (Real f σ)
  sample n σ (equation _ _ t ξ v) = do
    w , p ← evaluate n (run t (S.env σ ξ) ▷ [])
    refl ← evidence (state? position? (return w ▷ []) (return (S.val σ v) ▷ []))
    hit (resume-run p)

  Equal : State → State → Set
  Equal s t = Def.Converts (U.call s) (U.call t)

  -- A comparison may be suspended inside a larger consumer. Guess
  -- its suffix by depth, then check equality of the full states.
  drop : ℕ → Stack → Stack
  drop zero k = k
  drop (suc _) [] = []
  drop (suc n) (_ ∷ k) = drop n k

  record Use (fs : List Fact) (s : State) : Set where
    constructor using-fact
    field
      f : Fact
      member : At f fs
      suffix′ : Stack
      agrees : Equal s (at-stack f suffix′)

    resume-at = return (result′ f) ▷ suffix′

    sound : ∀ σ k → Real f σ → Equal (S.plug σ k s) (S.plug σ k resume-at)
    sound σ k h = Def.chain (within σ k agrees) (via (meet (h _ stop) stop))

  eligible : Position → Position → Choice ⊤
  eligible inside inside = hit tt
  eligible at-root at-root = hit tt
  eligible _ _ = miss

  module Lookup (boundary : Access) (where′ : Position) where
    open Access boundary using (module Read; module ToFull)
    open Read using (End; stop-at; module End; module Stopped)

    -- The empty suffix is the common case. Keep its stop proof.
    attach : ∀ n f → End (at-stack f []) → ∀ k → Choice (End (at-stack f k))
    attach n f h [] = hit h
    attach n f _ k = stop-at n (at-stack f k)

    find : ℕ → ∀ fs {s} → End s → Choice (Use fs s)
    find n [] a = miss
    find n (f ∷ fs) a with use-first
      where
      use-first : Choice (Use (f ∷ fs) _)
      use-first = do
        _ ← eligible where′ (position f)
        b ← stop-at n (at-stack f [])
        let k = drop (length (stack (End.target b))) (stack (End.target a))
        other′ ← attach n f b k
        e ← evidence (Stopped.decide a other′ position?)
        hit (using-fact f here k (ToFull.preserves e))
    ... | hit u = hit u
    ... | miss = do
      using-fact g p k e ← find n fs a
      hit (using-fact g (there p) k e)

-- Record only assumptions actually used. A shadowed branch still
-- has a local conversion to check, even if it cannot be selected.
data View (fs : List Fact) : State → Set where
  keep : View fs s
  replace : (u : Use fs s) → View fs (Use.resume-at u) → View fs s

target : View fs s → State
target {s = s} keep = s
target (replace _ h) = target h

used : View fs s → List Fact
used keep = []
used (replace u w) = Use.f u ∷ used w

Needs : Assignment → View fs s → Set
Needs _ keep = ⊤
Needs σ (replace u h) = Real (Use.f u) σ × Needs σ h

satisfy : ∀ {s} (w : View fs s) → Valid σ fs → Needs σ w
satisfy keep _ = tt
satisfy (replace u w) h = h (Use.member u) , satisfy w h

example : ℕ → ∀ σ (w : View fs s) → Choice (Needs σ w)
example n σ keep = hit tt
example n σ (replace u w) = do
  h ← sample n σ (Use.f u)
  k ← example n σ w
  hit (h , k)

-- A failed sample search says nothing. In contrast, two unequal
-- literals stay unequal under *every* substitution. Compare the
-- recorded premise with a real run in the client's visibility.
private
  separate : ∀ x y → Choice (∀ σ → ¬ (S.val σ x ≡ S.val σ y))
  separate (flag true) (flag false) = hit (λ _ ())
  separate (flag false) (flag true) = hit (λ _ ())
  separate (lit i) (lit j) with integer? i j
  ... | yes _ = miss
  ... | no ne = hit λ _ → λ { refl → ne refl }
  separate _ _ = miss

  conflict : Access → ℕ → ∀ f → Choice (∀ σ → ¬ Real f σ)
  conflict boundary n f = do
    v , path ← Access.Read.evaluate boundary n (at-stack f [])
    ne ← separate v (result′ f)
    hit λ σ r → ne σ (unique (S.steps σ (Access.ToFull.steps boundary path)) (complete r))

  impossible : Access → ℕ → (w : View fs s) → Choice (∀ σ → ¬ Needs σ w)
  impossible _ _ keep = miss
  impossible boundary n (replace u w) with conflict boundary n (Use.f u)
  ... | hit ne = hit (λ σ h → ne σ (fst h))
  ... | miss = then-match (impossible boundary n w) λ ne → hit (λ σ h → ne σ (snd h))

expose : (w : View fs s) → ∀ σ k → Needs σ w → Equal (S.plug σ k s) (S.plug σ k (target w))
expose keep _ _ _ = Def.same
expose (replace u w) σ k (p , h) = Def.chain (Use.sound u σ k p) (expose w σ k h)

private
  -- Each step is independently justified. The bound only limits
  -- simplification and cannot turn a miss into a conversion. One
  -- subject can be demanded repeatedly by the same transparent body.
  simplify : Position → Access → ∀ fs → ℕ → ℕ → ∀ s → View fs s
  simplify _ _ _ zero _ _ = keep
  simplify site boundary fs (suc d) n s with Access.Read.stop-at boundary n s
  ... | hit a@(Exec.Search.endpoint _ _ _ (Exec.Search.waiting _)) with Lookup.find boundary inside n fs a
  ...   | hit u = replace u (simplify inside boundary fs d n (Use.resume-at u))
  ...   | miss = keep
  simplify at-root boundary fs (suc d) n s | hit a@(Exec.Search.endpoint _ _ _ (Exec.Search.data-end _))
    with Lookup.find boundary at-root n fs a
  ... | hit u = replace u keep
  ... | miss = keep
  simplify _ _ _ (suc _) _ _ | _ = keep

  look : Position → Access → ∀ fs → ℕ → ∀ s → View fs s
  look _ _ [] _ _ = keep
  look site boundary fs@(_ ∷ _) n s = simplify site boundary fs n n s

view = look inside
index-view = look at-root

-- A condition can be inconsistent in an unreachable arm. If this
-- computation can already return, no equation of the arm is used,
-- even if those equations would imply a different answer.
module Computed (boundary : Access) where
  private
    open Access boundary using (lookup; module Read)
    module V = Dynamics lookup

    final : ∀ {v} → ¬ Read.Waiting (return v ▷ [])
    final ()

  unchanged : ∀ {v} → s V.↝ (return v ▷ []) → ∀ fs n → view boundary fs n s ≡ keep
  unchanged p [] n = refl
  unchanged p (_ ∷ _) zero = refl
  unchanged {s} p (_ ∷ _) (suc n) with Read.stop-at (suc n) s
  ... | hit (Read.endpoint _ r h (Read.waiting u)) =
    abort (final (subst Read.Waiting (V.ends-equal h refl (V.forks r p)) u))
  ... | hit (Read.endpoint _ _ _ (Read.data-end _)) = refl
  ... | miss = refl

-- Normalizing a subject is an optimization. A consumer can use a
-- returned value only with the equations that were followed.
data Resolution (fs : List Fact) (j : Job) : Set where
  decided : ∀ v → (∀ σ → Valid σ fs → ∀ {x} → Runs (S.task σ j) x → x ≡ S.val σ v) → Resolution fs j
  pending : Resolution fs j

resolve : Access → ∀ fs → ℕ → ∀ j → Choice (Resolution fs j)
resolve boundary fs n j with view boundary fs n (j ▷ [])
... | w with Access.Read.inspect-subject boundary n (target w)
...   | miss = miss
...   | hit (Access.Read.deferred _ _) = hit pending
...   | hit (Access.Read.known v p) = hit (decided v λ σ h r → unique (complete r)
    (continue (expose w σ [] (satisfy w h)) (S.steps σ (Access.ToFull.steps boundary p))))

module Compare (boundary : Access) (fs : List Fact) (n : ℕ) (l r z : State) where
  left′ = index-view boundary fs n l
  right′ = index-view boundary fs n r
  value′ = index-view boundary fs n z
  open Access boundary using (module Read; module ToFull)
  private
    a′ = target left′
    b′ = target right′
    c′ = target value′
    plan = Suspend.Build.normalize boundary n (Suspend.ask a′ b′ c′)
  reduce = Suspend.image plan

  normalized-left = reduce a′
  normalized-value = reduce c′
  module Reduced = Read.Goal normalized-left (reduce b′) normalized-value
  module Original = Goal l r z
  open Reduced public using (Claim; Left; Right; examine; obstructed)
  open Original public using (Instantiated; After)

  -- A cut resumes only computations known to terminate. This
  -- obligation is automatic at a typed instance of the source.
  Terminates = Suspend.Ready (Suspend.ask l r z)

  required-facts = used left′ ++ used right′ ++ used value′

  Required : Assignment → Set
  Required σ = Needs σ left′ × Needs σ right′ × Needs σ value′ × Suspend.Needs plan σ

  inconsistent : Choice (∀ σ → ¬ Required σ)
  inconsistent with impossible boundary n left′
  ... | hit ne = hit (λ σ h → ne σ (fst h))
  ... | miss with impossible boundary n right′
  ...   | hit ne = hit (λ σ h → ne σ (fst (snd h)))
  ...   | miss = then-match (impossible boundary n value′) λ ne → hit (λ σ h → ne σ (fst (snd (snd h))))

  private
    forward : ∀ {s t} → Equal s t → Finishes s → Finishes t
    forward eq (v , p) = v , continue (Def.reverse eq) p

    install : ∀ σ → Needs σ left′ → Needs σ right′ → Needs σ value′ → Terminates σ → Required σ
    install σ x y w (p , q , u) = x , y , w , Suspend.supply plan
      (forward (expose left′ σ [] x) p , forward (expose right′ σ [] y) q , forward (expose value′ σ [] w) u)

    along : ∀ {s t} → s ↝ t → Equal s t
    along p = via (meet p stop)

  enough : ∀ σ → Valid σ fs → Terminates σ → Required σ
  enough σ h = install σ (satisfy left′ h) (satisfy right′ h) (satisfy value′ h)

  check : ∀ σ → Terminates σ → Choice (Required σ)
  check σ done′ = do
    x ← example n σ left′
    y ← example n σ right′
    w ← example n σ value′
    hit (install σ x y w done′)

  commutes : Claim → ∀ σ k → Required σ → Instantiated σ k
  commutes e σ k (x , y , w , ok) =
    let τ , advance′ = Suspend.progress plan σ ok
        p , q = Reduced.commutes e τ k
        u = Def.reverse (Def.chain (expose value′ σ k w) (along (advance′ c′ k)))
        left-path = Def.chain (expose left′ σ k x) (along (advance′ a′ k))
        right-path = Def.chain (expose right′ σ k y) (along (advance′ b′ k))
    in Def.chain left-path (Def.chain (ToFull.preserves p) u) ,
       Def.chain right-path (Def.chain (ToFull.preserves q) u)

  finish : Claim → ∀ σ → Required σ → ∀ {v} → S.act σ z ↝ (return v ▷ []) → After σ v
  finish e σ h p =
    let l′ , r′ = commutes e σ [] h
    in continue l′ p , continue r′ p , p
