{-# OPTIONS --safe --without-K #-}

-- A single assignment determines both the machine input and the
-- first-order codes used for specialization. Only the actual fields
-- need readback. The callback tail may contain arbitrary closures.
open import Inference.Program.Syntax

module Inference.Program.Instantiation {Name : Set} (D : Language.Program Name) where

open import Foundation
open import Arithmetic.Natural using (predecessor)
open Language Name hiding (body; result; domains)
open import Inference.Program.Motive D
open import Data.Decision using (All; prepend)
open import Evidence.Decision using (Witness)
import Inference.Program.Substitution D as Sub
import Inference.Program.Readback Name as R
import Inference.Program.Shape as Shape
open T using (Code; ref; _∗_)

private
  in-range : ∀ (xs : Env) (ts : List Code) τ → All R.Data xs → length ts ≡ length xs →
    ∀ i → Witness (T.lookup i ts) → R.Data (prefix xs τ i)
  in-range [] [] τ h e i ()
  in-range [] (_ ∷ _) τ h ()
  in-range (_ ∷ _) [] τ h ()
  in-range (x ∷ xs) (t ∷ ts) τ h e zero _ = h here
  in-range (x ∷ xs) (t ∷ ts) τ h e (suc i) w =
    in-range xs ts τ (λ j → h (there j)) (cong predecessor e) i w

module AtInput (σ : Substitution) where
  -- Only free field references change. Rigid names, constructor tags
  -- and opaque positions stay symbolic. A substituted data code is
  -- inserted whole, so an integer payload never acts as another slot.
  name : ℕ ⊎ ℕ → Code
  name (inl (suc (suc (suc (suc (suc i)))))) with R.read (σ i)
  ... | hit t = embed t
  ... | miss = ref (inl (5 + i))
  name n = ref n

  open Sp.Under name using (option; act; pair)
  open Sub σ using (val; env)

  Natural : Value → Set
  Natural x = quote-one (val x) ≡ option (quote-one x)

  at-slot : ∀ i → R.Data (σ i) → Natural (neutral i)
  at-slot i (t , p) rewrite p = refl

  -- Constructor labels and prior positions are fixed. Only the
  -- values plugged into those positions depend on the caller.
  private
    Preserved : T.Pattern → T.Pattern → Set
    Preserved p q = Sp.Under.pat name p ≡ q

    module ShapeAction = Shape.Preserve code-shape code-shape Preserved refl
      (λ { false → refl ; true → refl }) (cong₂ (λ x y → node 1 ∗ x ∗ y))
      (λ { left → cong (node 3 ∗_) ; right → cong (node 4 ∗_) })

    unchanged′ : ∀ i n → Shape.Aligned Preserved (projections i n) (projections i n)
    unchanged′ i zero = Shape.nil
    unchanged′ i (suc n) = Shape.cons refl (unchanged′ (suc i) n)

  fixed : ∀ h n → Sp.Under.pat name (constructed h n) ≡ constructed h n
  fixed h n = ShapeAction.whole h (unchanged′ 0 n)

  fresh : ∀ i n → All R.Data (env (variables i n)) → All Natural (variables i n)
  fresh i zero h ()
  fresh i (suc n) h = prepend (at-slot i (h here)) (fresh (suc i) n (λ j → h (there j)))

  sequence : ∀ xs {ts} → All Natural xs → quote-all xs ≡ hit ts → quote-all (env xs) ≡ hit (map act ts)
  sequence [] h refl = refl
  sequence (x ∷ xs) h eq with quote-one x in p | quote-all xs in q | eq
  ... | miss | _ | ()
  ... | hit _ | miss | ()
  ... | hit a | hit as | refl rewrite trans (h here) (cong option p) | sequence xs (λ j → h (there j)) q = refl

  -- Recognition by the source call checker forces every actual to be
  -- one of the classifier slots. This excludes residual and literal
  -- codes without any extra hypothesis about the supplied program.
  module Operands (ts : List Code) (read : ∀ i → Witness (T.lookup i ts) → R.Data (σ i)) where
    private
      local : ∀ x c → R.read x ≡ hit c → Witness (classify-slot ts (embed c)) → Natural x
      local x (R.ref (suc (suc (suc (suc (suc i)))))) p w =
        subst Natural (sym (R.faithful {x = x} {y = neutral i} p refl refl)) (at-slot i (read i w))
      local x (R.ref 0) p ()
      local x (R.ref 1) p ()
      local x (R.ref 2) p ()
      local x (R.ref 3) p ()
      local x (R.ref 4) p ()
      local x (_ R.∙ _) p ()

    actual : ∀ xs {cs} → quote-all xs ≡ hit cs → All (Witness ∘ classify-slot ts) cs → All Natural xs
    actual [] e h ()
    actual (x ∷ xs) e h with R.read x in p | quote-all xs in q | e
    ... | miss | _ | ()
    ... | hit _ | miss | ()
    ... | hit c | hit cs | refl = prepend (local x c p (h here)) (actual xs q (λ j → h (there j)))

module Checked {fuel q c} (s : Review.Site fuel q c) (d : Review.Site.Check.Derivation s)
    (xs : Env) (n : length (Constructor.types c) ≡ length xs) (visible : All R.Data xs) (τ : Substitution) where
  open Review.Site s
  open Constructor c
  σ = prefix xs τ
  module Read = AtInput σ
  open Sp.Under Read.name using (act; option; pat; instantiate)
  open Review.Site.Checked.After s d Read.name public

  private
    same : Sub.env σ fresh ≡ xs
    same = trans (cong (λ k → Sub.env σ (variables 0 k)) n) (supplied xs τ)
    slots = Read.fresh 0 (length types) (subst (All R.Data) (sym same) visible)
    size = trans (Sp.arity (T.prefix [] []) types field-codes declared) n
    module Args = Read.Operands domains (in-range xs domains τ visible size)
    known = Sp.From.known infer callee actuals (hit expected) d

  source-fields : quote-all xs ≡ hit (map act field-codes)
  source-fields = subst (λ vs → quote-all vs ≡ hit (map act field-codes)) same (Read.sequence fresh slots positions)

  actual-constructor : T.inst [] (map act field-codes) expression ≡ hit (act scrutinee)
  actual-constructor = trans (cong (T.inst [] (map act field-codes)) (sym (Read.fixed head (length types))))
    (trans (instantiate [] field-codes expression) (cong option reconstructed))

  source-subject : quote-one (make head xs) ≡ hit (act scrutinee)
  source-subject = trans (sym (assemble xs n source-fields)) actual-constructor

  actual-motive : T.inst [] (map act field-codes) (Sp.rebuild expression (pat motive)) ≡ hit (act expected)
  actual-motive = trans (Sp.rebuilt [] (map act field-codes) expression (pat motive) actual-constructor) motive-after

  source-arguments : quote-all (Sub.env σ arguments) ≡ hit (map act operands)
  source-arguments = Read.sequence arguments (Args.actual arguments quoted-arguments known) quoted-arguments
