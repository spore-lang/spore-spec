{-# OPTIONS --safe --without-K #-}

-- Executing only the first matching row is enough for computation, but
-- cannot justify ignoring an ill-typed later arm. A positive certificate
-- must account for every constructor AND every syntactic result site.
open import Inference.Program.Syntax

module Inference.Program.Clauses {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name hiding (check)
open import Inference.Program.Motive D
open import Evidence.Decision using (Witness; extract; nat?)
open import Data.Decision using (Eq; All; all?; at?; prepend; accepts; from-yes)

-- Both a bare test and a test inside a product share the same
-- exhaustive alternatives. Order here is independent of source order.
data Binary : Set where
  bits : Binary
  variants : List T.Pattern → List T.Pattern → Binary

low high : Binary → Constructor
low bits = form (boolean false) []
low (variants xs ys) = form (alternative left) xs
high bits = form (boolean true) []
high (variants xs ys) = form (alternative right) ys

data View : Set where
  record′ : List T.Pattern → View
  branches : Binary → View
  followed : Binary → List T.Pattern → List T.Pattern → View

pattern bool′ = branches bits
pattern cases xs ys = branches (variants xs ys)

constructors : View → List Constructor
constructors (record′ ts) = form product′ ts ∷ []
constructors (branches s) = low s ∷ high s ∷ []
constructors (followed s xs ys) = extend (low s) xs ∷ extend (high s) ys ∷ []

Path = List ℕ

mutual
  leaves : Term → List Path
  leaves (let-in _ t) = leaves t
  leaves (match _ bs) = rows 0 bs
  leaves _ = [] ∷ []

  rows : ℕ → Rows → List Path
  rows i end = []
  rows i (arm _ _ t bs) = map (i ∷_) (leaves t) ++ rows (suc i) bs

private
  path? : Eq Path
  path? [] [] = yes refl
  path? [] (_ ∷ _) = no λ ()
  path? (_ ∷ _) [] = no λ ()
  path? (x ∷ xs) (y ∷ ys) with nat? x y | path? xs ys
  ... | yes refl | yes refl = yes refl
  ... | no bad | _ = no λ { refl → bad refl }
  ... | _ | no bad = no λ { refl → bad refl }

  _>>=_ = then-match

module Check (fuel : ℕ) (q : Source) (v : View) where
  shapes = constructors v
  sites = leaves (Source.term q)

  record Row (c : Constructor) : Set where
    constructor checked
    open Review fuel q c
    field
      site′ : Site
      inspected : inspect ≡ hit site′
      proof : Site.Check.Derivation site′
    open Site site′ public
    module Derivation = Checked proof

  private
    check : ∀ c → Choice (Row c)
    check c with Review.inspect fuel q c in e
    ... | miss = miss
    ... | hit x with Review.Site.Check.check x
    ...   | no _ = miss
    ...   | yes d = hit (checked x e d)

    gather : ∀ cs → Choice (All Row cs)
    gather [] = hit (λ ())
    gather (c ∷ cs) = do
      r ← check c
      rs ← gather cs
      hit (prepend r rs)

  paths : ∀ cs → All Row cs → List Path
  paths [] rs = []
  paths (c ∷ cs) rs = Row.path (rs here) ∷ paths cs (λ i → rs (there i))

  record Certificate : Set where
    constructor complete
    field
      typed : All Row shapes
      covered : All (λ is → At is (paths shapes typed)) sites

  coverage : (rs : All Row shapes) → Dec (All (λ is → At is (paths shapes rs)) sites)
  coverage rs = all? (λ is → at? path? is (paths shapes rs)) sites

  -- A replay already has the derivation at each observed site. Keep
  -- those very rows in the certificate and check only their coverage.
  certify : (rs : All Row shapes) → accepts (coverage rs) ≡ true → Certificate
  certify rs ok = complete rs (from-yes (coverage rs) ok)

  -- This sufficient check can decline overlapping rows. A miss is not
  -- exported as a rejection by the source language.
  verify : Choice Certificate
  verify with gather shapes
  ... | miss = miss
  ... | hit rs with coverage rs
  ...   | no _ = miss
  ...   | yes h = hit (complete rs h)

  recover : Witness verify → Certificate
  recover = extract verify

  -- Refute the very same judgment that a successful replay constructs.
  -- A missing probe or an insufficient budget gives no such refutation.
  refute : ∀ {c} (i : At c shapes) {x : Review.Site fuel q c} →
    Review.inspect fuel q c ≡ hit x → ¬ Review.Site.Check.Derivation x → ¬ Certificate
  refute i p bad cert =
    let r = Certificate.typed cert i
    in bad (subst Review.Site.Check.Derivation (T.inj (trans (sym (Row.inspected r)) p)) (Row.proof r))
