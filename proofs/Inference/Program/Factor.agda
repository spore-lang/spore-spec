{-# OPTIONS --safe --without-K #-}

-- A branch refinement must factor every successful concrete match.
-- New pattern fields may determine a free slot, but cannot rewrite the
-- name behind an old integer exclusion. All other slots are retained.
open import Inference.Program.Syntax

module Inference.Program.Factor (Name : Set) where

open import Foundation
open Language Name
open import Inference.Program.Match Name
open import Inference.Program.Skeleton Name
open import Inference.Program.Refinement Name using (joined; Binding; module Binding; entered)
open import Evidence.Decision using (integer?; nat?)
import Evidence.Matrix as M

Assignment = ℕ → Value

private
  _>>=_ = then-match
  variable
    p q : Pattern
    x y l r : Value
    σ τ υ : Assignment
    i j : ℤ
    ks : List ℤ

-- An unguarded failed literal supplies information to the remaining
-- rows. A failed guard does not license any exclusion of its own.
data Prior : Set where
  except-for : List ℤ → Prior
  forced : Bool → Prior

initial = except-for []

respects : Prior → Value → Set
respects (except-for []) x = ⊤
respects (except-for (i ∷ ks)) x = Σ ℤ λ j → (x ≡ lit j) × (¬ At j (i ∷ ks))
respects (forced b) x = x ≡ flag b

after : Prior → Pattern → Prior
after _ (test false) = forced true
after _ (test true) = forced false
after (except-for ks) (number i) = except-for (i ∷ ks)
after h _ = h

private
  absent : respects (except-for ks) (lit j) → ¬ At j ks
  absent {[]} _ ()
  absent {_ ∷ _} (_ , refl , h) = h

  excluded : respects (except-for ks) (lit j) → probe (number i) (lit j) ≡ failed →
    respects (except-for (i ∷ ks)) (lit j)
  excluded {ks} {j} {i} h e with integer? j i | e
  ... | yes _ | ()
  ... | no ne | _ = j , refl , λ { here → ne refl ; (there a) → absent {ks} h a }

module Failure (D : Program) where
  open import Inference.Program.Relation D using (Related; scalar)
  open import Inference.Program.Patterns using (Fits; numeral; truth)
  continue : ∀ {d a g Γ m} (h : Prior) → Fits d a g p Γ m → Related a x y →
    respects h x → probe p x ≡ failed → respects (after h p) x
  continue (except-for ks) (numeral {i = i}) (scalar j) h = excluded {ks} {j} {i} h
  continue (forced _) numeral _ h _ = h
  continue _ (truth {c = false}) (scalar false) _ ()
  continue _ (truth {c = false}) (scalar true) _ _ = refl
  continue _ (truth {c = true}) (scalar false) _ _ = refl
  continue _ (truth {c = true}) (scalar true) _ ()
  continue {p = annotated _ _} _ _ _ h _ = h
  continue {p = discard _} _ _ _ h _ = h
  continue {p = bind} _ _ _ h _ = h
  continue {p = tag _ _} _ _ _ h _ = h
  continue {p = empty} _ _ _ h _ = h
  continue {p = ordered _ _ _ _} _ _ _ h _ = h

record Patch : Set where
  constructor patch
  field
    fill : Assignment
    old : ℕ → ℕ

  open Transform fill (neutral ∘ old) public

  Factors : Assignment → Assignment → Set
  Factors σ τ = (∀ i → Change.val τ (fill i) ≡ σ i) × (∀ i → τ (old i) ≡ σ i)

  module Under {σ τ} (h : Factors σ τ) = Via fill old τ σ (fst h) (snd h)

  update : Binding → Binding
  update b = entered pat (val subject) (env prefix) (env outer)
    (subst (λ z → Stable z (probe pat (val subject))) success (stable pat subject))
    where open Binding b

identity : Patch
identity = patch neutral id

under : Patch
under = patch (neutral ∘ suc) suc

infixl 5 _then_
_then_ : Patch → Patch → Patch
f then g = patch (Patch.val g ∘ Patch.fill f) (Patch.old g ∘ Patch.old f)

chain : ∀ {f g} → Patch.Factors f σ τ → Patch.Factors g τ υ → Patch.Factors (f then g) σ υ
chain {f = f} {g} h e =
  (λ i → trans (Patch.Under.value g e (Patch.fill f i)) (fst h i)) ,
  (λ i → trans (snd e (Patch.old f i)) (snd h i))

record Refinement (h : Prior) (p : Pattern) (x : Value) : Set where
  constructor refine
  field
    edit : Patch
    recover : ∀ σ → respects h (Change.val σ x) → Success p (Change.val σ x) →
      Σ Assignment λ τ → Patch.Factors edit σ τ

private
  variable h : Prior
  same : Refinement h p x
  same = refine identity λ σ _ _ → σ , (λ _ → refl) , (λ _ → refl)

  replace : ℕ → Value → (ℕ → ℕ) → Patch
  replace i v f = patch chosen f
    where
    chosen : Assignment
    chosen j with nat? i j
    ... | yes _ = v
    ... | no _ = neutral (f j)

  extends : ∀ {v i f} → Change.val τ v ≡ σ i → (∀ j → τ (f j) ≡ σ j) →
    Patch.Factors (replace i v f) σ τ
  extends {τ} {σ} {v} {i} {f} eq e = holds , e
    where
    holds : ∀ j → Change.val τ (Patch.fill (replace i v f) j) ≡ σ j
    holds j with nat? i j
    ... | yes refl = eq
    ... | no _ = e j

  insert : ∀ {h p} i → Shape p → Refinement h p (neutral i)
  insert i (shape v f supply) = refine (replace i v f) λ σ _ success →
    let τ , old , eq = supply success σ in τ , extends {v = v} {i} {f} eq old

  residual-slot : ∀ {p} h i → Refinement h p (neutral i)
  residual-slot (except-for []) _ = same
  residual-slot {p} (except-for (j ∷ ks)) i = refine (replace i (other (j ∷ ks) i) id) proof
    where
    proof : ∀ σ → respects (except-for (j ∷ ks)) (σ i) → Success p (σ i) →
      Σ Assignment λ τ → Patch.Factors (replace i (other (j ∷ ks) i) id) σ τ
    proof σ (u , eq , outside) _ = σ , extends {v = other (j ∷ ks) i} {i} {id} keep (λ _ → refl)
      where
      keep : restrict (j ∷ ks) (σ i) ≡ σ i
      keep rewrite eq with M.present u (j ∷ ks)
      ... | yes found′ = abort (outside found′)
      ... | no _ = refl
  residual-slot (forced b) i = refine (replace i (flag b) id) λ σ eq _ →
    σ , extends {v = flag b} {i} {id} (sym eq) (λ _ → refl)


  separate : ∀ o k c → Columns.Picks o x y l r →
    Success (ordered o k p q) (pack c x y) → Success p l × Success q r
  separate o tuple item _ (_ , ())
  separate o item tuple _ (_ , ())
  separate {l = l} {r} {p} {q} o tuple tuple pick (_ , eq) rewrite Columns.picked pick =
    let xs , ys , a , b , _ = joined {a = probe p l} {probe q r} eq in (xs , a) , (ys , b)
  separate {l = l} {r} {p} {q} o item item pick (_ , eq) rewrite Columns.picked pick =
    let xs , ys , a , b , _ = joined {a = probe p l} {probe q r} eq in (xs , a) , (ys , b)

  component : ∀ s t → Success (tag s p) (wrap t x) → Success p x
  component left left h = h
  component left right (_ , ())
  component right left (_ , ())
  component right right h = h

  -- The second subpattern sees the refinement of the first, even
  -- when they test two occurrences of the very same free variable.
  pair : ∀ o k c → Columns.Picks o x y l r → (a : Refinement initial p l) →
    Refinement initial q (Patch.val (Refinement.edit a) r) →
    Refinement h (ordered o k p q) (pack c x y)
  pair {l = l} {r} {p} {q} o k c pick (refine f a) (refine g b) =
    refine (f then g) λ σ _ ok →
      let left′ , right′ = separate {p = p} {q} o k c (Change.remap σ pick) ok
          τ , e = a σ tt left′
          υ , d = b τ tt (subst (Success q) (sym (Patch.Under.value f e r)) right′)
      in υ , chain {f = f} {g} e d

narrow : ∀ h p x → Choice (Refinement h p x)
narrow h (annotated a p) x = do
  refine f r ← narrow h p x
  hit (refine f r)
narrow h (discard _) (neutral i) = hit (residual-slot h i)
narrow h bind (neutral i) = hit (residual-slot h i)
narrow h p (neutral i) = then-match (skeleton p) (hit ∘ insert i)
narrow h (tag s p) (wrap t x) = do
  refine f r ← narrow initial p x
  hit (refine f λ σ _ ok → r σ tt (component s t ok))
narrow h (ordered o k p q) (pack c x y) = do
  l , r , pick ← Columns.pick o x y
  a ← narrow initial p l
  b ← narrow initial q (Patch.val (Refinement.edit a) r)
  hit (pair o k c pick a b)
narrow _ _ _ = hit same
