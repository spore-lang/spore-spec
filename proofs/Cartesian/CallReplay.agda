{-# OPTIONS --safe --without-K --two-level #-}

-- Readback protocol. Inputs are taken from the parsed declaration,
-- caller context and unelaborated call. Observations contain only
-- data from the checked term. Neither supplies a typing derivation.
module Cartesian.CallReplay where

open import Foundation public
open import Evidence.Decision using (nat?)
open import Cartesian.CallClauses nat? public hiding (nat?)
open import Inference.Telescope nat? public using (Body; empty; use; Program; program; signature; returns)
open import Inference.Telescope nat? using (telescope; module Over)
open import Cartesian.Faces public using (Face; at; const; meet; join; var; bound; _+ᵈ_)
open import Cartesian.Cover ℕ nat? using (Clause)
open import Cartesian.Guard using (tests; arrange)

-- Disjoint names for builtins and caller locals. Universe levels have
-- already been fixed to the small universe by this fragment.
type int bool list id-type : Code
type = ref 0
int = ref 1
bool = ref 2
list = ref 3
id-type = ref 4

local : ℕ → Code
local i = ref (5 + i)

-- Caller annotations are in binder order. A type argument can itself
-- be a list type. No equalities of the interpreted carriers are tested.
data Origin : Code → Set where
  small : ∀ {v} → Origin v
  bound-at : (i : ℕ) → Origin (local i)
  unknown : ∀ {v} → Origin v

classifier : ∀ {v} → List Code → Origin v → Choice Code
classifier Γ small = hit type
classifier Γ (bound-at i) = lookup i Γ
classifier Γ unknown = miss

origin : List Code → ∀ v → Origin v
origin Γ (ref 1) = small
origin Γ (ref 2) = small
origin Γ (ref (suc (suc (suc (suc (suc i)))))) = bound-at i
origin Γ (ref 3 ∙ a) with classifier Γ (origin Γ a)
... | hit (ref 0) = small
... | _ = unknown
origin Γ _ = unknown

infer : List Code → Code → Choice Code
infer Γ v = classifier Γ (origin Γ v)

-- Read only transparent bodies in the observer. A projection uses the
-- actual substitution, even when its binder was absent from the source
-- call. Empty list constructors retain their element type in core.
data Value : Set where
  nil named : Code → Value

unfold : List Code → Body → List Code → Code → Choice Value
unfold Γ empty xs (ref 3 ∙ t) = hit (nil t)
unfold Γ empty xs _ = miss
unfold Γ (use i) xs t = then-match (lookup i xs) λ v → check v (infer Γ v)
  where
    check : Code → Choice Code → Choice Value
    check v miss = miss
    check v (hit u) with codes u t
    ... | yes _ = hit (named v)
    ... | no _ = miss

record Call : Set where
  constructor invoke
  field
    callee : ℕ
    inputs operands domains : List Code
    specialized : Code
    reduced : Choice Value
open Call public

data Observation : Set where
  assertion : Call → Code → Code → Observation
  returned : Call → Code → Observation
  boundary : ℕ → Code → Code → List (Clause × Call) → Observation

-- A successful replay gives the derivation itself. A negative result
-- rules out *all* derivations for this query, including alternate
-- implicit solutions. The observation is never an input to the search.
module Inspect {D : Set} (Γ : List Code) (read : D → Observation) (test : Dec D) where
  private
    observe : Dec D → Choice (List Code × Observation)
    observe (yes d) = hit (Γ , read d)
    observe (no _) = miss

    capture : ∀ r {t} → observe r ≡ hit t → Σ D λ d → (Γ , read d) ≡ t
    capture (yes d) p = d , inj p
    capture (no _) ()

    reject : ∀ r → observe r ≡ miss → ¬ D
    reject (yes _) ()
    reject (no bad) _ = bad

  replay = observe test
  verified = capture test
  impossible = reject test

module Query (Γ : List Code) (key : ℕ) (src : Program) (a : Arguments) where
  private f = signature src
  module A = In.Apply (infer Γ) f a
  open Over (infer Γ) using (assemble; stack) renaming (domains to classifiers)

  call : ∀ want → A.Derivation want → Call
  call want d = invoke key (fst d) (actuals a)
    (classifiers (telescope f) feed) t (unfold Γ (returns src) (stack (telescope f) feed []) t)
    where
      feed = assemble f a want d
      t = A.output want d

module Direct (Γ : List Code) (key : ℕ) (src : Program) (a : Arguments) (want : Choice Code) where
  open In.Apply (infer Γ) (signature src) a want public

  read : Derivation → Observation
  read d = returned (Query.call Γ key src a want d) (output d)

  open Inspect Γ read check public

-- Check the restricted refl(z) rule for a goal f(args) ~= z. The
-- head must reduce to this exact local, even when several locals
-- share a type. Decidability here concerns codes, never semantic Id.
module Compare (Γ : List Code) (key : ℕ) (src : Program) (a : Arguments)
    (z : Code) where
  open Query Γ key src a
  open A miss

  Converts : Derivation → Set
  Converts d = reduced (call miss d) ≡ hit (named z)
  Proof = Σ Derivation Converts

  private
    matches : ∀ v → Dec (v ≡ hit (named z))
    matches miss = no λ ()
    matches (hit (nil _)) = no λ ()
    matches (hit (named x)) with codes x z
    ... | yes p = yes (cong (hit ∘ named) p)
    ... | no bad = no (bad ∘ cong (λ { (hit (named y)) → y ; _ → z }))

    decide : Dec Proof
    decide with check
    ... | no bad = no (bad ∘ fst)
    ... | yes d with matches (reduced (call miss d))
    ...   | yes e = yes (d , e)
    ...   | no bad = no λ { (d′ , e) → bad (subst Converts (coherent d′ d) e) }

  read : Proof → Observation
  read (d , _) = assertion (call miss d) (output d) z

  open Inspect Γ read decide public

module Side (Γ : List Code) (key : ℕ) (src : Program) (a : Arguments)
    (i : ℕ) (l r : Code) (φ : Face ℕ) where
  ends : ⊤ → Bool → Code
  ends _ false = l
  ends _ true = r
  private module F = For (λ _ _ → yes refl) ends (infer Γ) (signature src) a
  open F public using (inputs)
  n : F.Expected (ℕ +ᵈ ⊥)
  n = F.project tt (var (bound i))
  open F.Wall nat? n φ using (module C; cs; Result)
  open F.Wall nat? n φ public using (passes; verdict)

  table : ∀ cs → C.Each cs → List (Clause × Call)
  table [] _ = []
  table (c ∷ cs) ((t , d , _) , ds) =
    (tests (arrange c) , Query.call Γ key src a (hit t) d) ∷ table cs ds

  read : C.Accepted cs → Observation
  read d = boundary i l r (table cs (fst d))

  private
    to-dec : Result → Dec (C.Accepted cs)
    to-dec (inl d) = yes d
    to-dec (inr bad) = no (C.rejects bad)

  open Inspect Γ read (to-dec verdict) public
