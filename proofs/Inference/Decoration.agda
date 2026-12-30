{-# OPTIONS --safe --without-K #-}

-- Lift the original constraint search to representatives of the same
-- codes. The index pins down both success and the entire solution.
-- No new metavariables, unification or reduction test is introduced.
open import Foundation
open import Evidence.Decision using (nat?)
open import Inference.Matching nat? using (find; _or_; split-app; gather)
open import Inference.Telescope nat? hiding (nat?)
import Inference.Conversion as C
open C using (Term; name; _·_; delta; normal)

module Inference.Decoration {P : C.Call → Program → Term → List Term → Set} where

-- Keep the proof at every occurrence, including operands ignored by
-- the selected projection and arguments inserted by the solver.
mutual
  All : Term → Set
  All (name _) = ⊤
  All (a · b) = All a × All b
  All (delta c b t xs) = P c b t xs × All t × Every xs

  Every : List Term → Set
  Every [] = ⊤
  Every (x ∷ xs) = All x × Every xs

leaves : ∀ t → All (C.embed t)
leaves (ref _) = tt
leaves (a ∙ b) = leaves a , leaves b

record View (t : Code) : Set where
  constructor view
  field
    form : Term
    reads : normal form ≡ hit t
    proof : All form
open View public

private
  variable
    t u v : Code
    xs ys : List Code
    qs rs : List Equation

literal : ∀ t → View t
literal t = view (C.embed t) (C.read-embed t) (leaves t)

pin : hit t ≡ hit u → View t → View u
pin e (view x h p) = view x (trans h e) p

app : View t → View u → View (t ∙ u)
app (view x p h) (view y q k) = view (x · y) (cong₂ _⊛_ p q) (h , k)

private
  -- Only the nominal spine is inspected. Stop as soon as a meta
  -- captures a subterm, even if that subterm is itself a redex.
  mutual
    parts : ∀ x → All x → normal x ≡ hit (t ∙ u) → View t × View u
    parts (name _) _ ()
    parts (a · b) (p , q) e =
      let h = split-app (normal a) (normal b) e in view a (fst h) p , view b (snd h) q
    parts (delta _ (program _ empty) t _) (_ , p , _) e =
      let h = split-app (hit (ref 0)) (normal t) e in view (name 0) (fst h) tt , view t (snd h) p
    parts (delta _ (program _ (use i)) _ xs) (_ , _ , ps) e = selected i xs ps e

    selected : ∀ i xs → Every xs → C.select i xs ≡ hit (t ∙ u) → View t × View u
    selected _ [] _ ()
    selected zero (x ∷ _) (p , _) h = parts x p h
    selected (suc i) (_ ∷ xs) (_ , ps) h = selected i xs ps h

split : View (t ∙ u) → View t × View u
split (view x h p) = parts x p h

Option : Choice Code → Set
Option miss = ⊤
Option (hit t) = View t

bundle : ∀ x → Option x
bundle miss = tt
bundle (hit t) = literal t

obtain : ∀ x → Option x → x ≡ hit t → View t
obtain (hit _) v e = pin e v
obtain miss _ ()

join : ∀ x y → Option x → Option y → Option (x ⊛ y)
join miss _ _ _ = tt
join (hit _) miss _ _ = tt
join (hit _) (hit _) a b = app a b

data Vector : List Code → Set where
  []ᵛ : Vector []
  _∷ᵛ_ : View t → Vector xs → Vector (t ∷ xs)

terms : Vector xs → List Term
terms []ᵛ = []
terms (x ∷ᵛ xs) = form x ∷ terms xs

all-terms : (vs : Vector xs) → Every (terms vs)
all-terms []ᵛ = tt
all-terms (x ∷ᵛ xs) = proof x , all-terms xs

entry : ∀ i → Vector xs → Option (lookup i xs)
entry _ []ᵛ = tt
entry zero (x ∷ᵛ _) = x
entry (suc i) (_ ∷ᵛ xs) = entry i xs

instantiate : Vector xs → Vector ys → ∀ p → Option (inst xs ys p)
instantiate as bs (rigid t) = literal t
instantiate as bs (meta i) = entry i as
instantiate as bs (prior i) = entry i bs
instantiate {xs} {ys} as bs (p ∗ q) =
  join (inst xs ys p) (inst xs ys q) (instantiate as bs p) (instantiate as bs q)

-- Attach the raw right hand side to each *existing* equation.
Origins : List Equation → Set
Origins [] = ⊤
Origins (invalid ∷ _) = ⊤
Origins (match _ _ t ∷ qs) = View t × Origins qs

append : ∀ qs rs → Origins qs → Origins rs → Origins (qs ++ rs)
append [] _ _ ys = ys
append (invalid ∷ _) _ _ _ = tt
append (match _ _ _ ∷ qs) rs (x , xs) ys = x , append qs rs xs ys

private
  first : ∀ a b → Option a → Option b → Option (a or b)
  first miss _ _ y = y
  first (hit _) _ x _ = x

  locate : ∀ i p t → View t → Option (find i p t)
  locate _ (rigid _) _ _ = tt
  locate _ (prior _) _ _ = tt
  locate i (meta j) _ x with nat? i j
  ... | yes _ = x
  ... | no _ = tt
  locate _ (_ ∗ _) (ref _) _ = tt
  locate i (p ∗ q) (t ∙ u) (view x e h) =
    let a , b = parts x h e in first (find i p t) (find i q u) (locate i p t a) (locate i q u b)

from : ∀ i qs → Origins qs → Option (source i qs)
from _ [] _ = tt
from _ (invalid ∷ _) _ = tt
from i (match p _ t ∷ qs) (x , xs) =
  first (find i p t) (source i qs) (locate i p t x) (from i qs xs)

-- Recover the same vector for every solution, including one obtained
-- by later restriction. Equality of the normal codes is not guessed.
gathered : ∀ i n qs → Origins qs → ∀ xs → gather i n qs ≡ hit xs → Vector xs
gathered _ zero _ _ _ e = subst Vector (inj e) []ᵛ
gathered i (suc n) qs os xs e with source i qs | from i qs os | e
... | miss | _ | ()
... | hit t | x | p with gather (suc i) n qs in eq | p
...   | miss | ()
...   | hit us | q = subst Vector (inj q) (x ∷ᵛ gathered (suc i) n qs os us eq)

solution : ∀ n qs → Origins qs → ∀ xs → Problem.Valid n qs xs → Vector xs
solution n qs os xs d = gathered 0 n qs os xs (Problem.recover n qs xs d)

-- A transparent body uses a de Bruijn index into this reverse stack.
push : Vector xs → Vector ys → Vector (reverse-onto xs ys)
push []ᵛ bs = bs
push (x ∷ᵛ as) bs = push as (x ∷ᵛ bs)

at-index : ∀ i (as : Vector xs) → C.select i (terms as) ≡ lookup i xs
at-index _ []ᵛ = refl
at-index zero (x ∷ᵛ _) = reads x
at-index (suc i) (_ ∷ᵛ as) = at-index i as

private
  reverse-terms : (as : Vector xs) (bs : Vector ys) →
    terms (push as bs) ≡ reverse-onto (terms as) (terms bs)
  reverse-terms []ᵛ _ = refl
  reverse-terms (x ∷ᵛ as) bs = reverse-terms as (x ∷ᵛ bs)

-- Read the raw stack back in binder order, including positions
-- inferred from a result annotation or from an operand's classifier.
forward-index : (as : Vector xs) (bs : Vector ys) → ∀ i →
  C.select i (reverse-onto (terms (push bs (push as []ᵛ))) []) ≡ lookup i (xs ++ ys)
forward-index {xs} {ys} as bs i =
  let stack = push bs (push as []ᵛ)
  in trans (cong (C.select i) (sym (reverse-terms stack []ᵛ)))
    (trans (at-index i (push stack []ᵛ)) (cong (lookup i) (forward xs ys)))
