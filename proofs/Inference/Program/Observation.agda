{-# OPTIONS --safe --without-K #-}

-- Compare an independent checker observation with the derivation at
-- the selected leaf. Positions, classifiers and the first failing
-- conversion are observable separately. A missing check is not a no.
open import Inference.Program.Syntax

module Inference.Program.Observation {Name : Set} (D : Language.Program Name) where

open import Foundation
open import Agda.Builtin.Nat using () renaming (_-_ to _∸_)
open import Arithmetic.Natural using (+-suc; +-zero)
open Language Name hiding (body; result; domains)
open import Data.Decision using (accepts)
open import Inference.Program.Motive D
open T using (Code)

data Visit : Set where
  argument : Value → Code → Code → Bool → Visit
  result : Value → Env → Code → Code → Bool → Visit

record Report : Set where
  constructor report
  field
    route : List ℕ
    subject : Code
    classifiers : List Code
    locals : List (Value × Code)
    checks : List Visit
    success : Bool

private
  _>>=_ = then-match

  -- The last visit records both callee and operands. A bad operand
  -- stops inference before a checked application can exist.
  visits : Value → Env → Code → Code → Env → List Code → List Code → Choice (List Visit)
  visits f args a b [] [] [] = hit (result f args a b (accepts (T.codes a b)) ∷ [])
  visits f args a b (x ∷ xs) (s ∷ ss) (t ∷ ts) with T.codes s t
  ... | no _ = hit (argument x s t false ∷ [])
  ... | yes _ = do
    es ← visits f args a b xs ss ts
    hit (argument x s t true ∷ es)
  visits _ _ _ _ _ _ _ = miss

  classify : ∀ {A : Set} → (A → Choice Code) → List A → Choice (List Code)
  classify infer [] = hit []
  classify infer (x ∷ xs) = do
    t ← infer x
    ts ← classify infer xs
    hit (t ∷ ts)

  project-all : List Code → List ℕ → Choice (List Code)
  project-all xs = classify (λ i → T.lookup i xs)

  projected-spine : T.Pattern → List ℕ → T.Pattern
  projected-spine f [] = f
  projected-spine f (i ∷ is) = projected-spine (f T.∗ T.prior (suc i)) is

  module Project (σ : ℕ ⊎ ℕ → Code) where
    open Sp.Under σ

    under : ∀ xs is {ys} → project-all xs is ≡ hit ys →
      project-all (map act xs) is ≡ hit (map act ys)
    under xs [] refl = refl
    under xs (i ∷ is) eq with T.lookup i xs in h | project-all xs is in t | eq
    ... | miss | _ | ()
    ... | hit _ | miss | ()
    ... | hit x | hit ys | refl rewrite trans (get i xs) (cong option h) | under xs is t = refl

  local-type : List Code → Value → Choice Code
  local-type ts (neutral i) = T.lookup i ts
  local-type _ _ = miss

  bindings : List Code → Env → Choice (List (Value × Code))
  bindings ts [] = hit []
  bindings ts (x ∷ xs) = do
    t ← local-type ts x
    rest ← bindings ts xs
    hit ((x , t) ∷ rest)

  -- Recover the number of local bindings from the selected environment
  -- and the original caller. No observer input is needed.
  split-locals : Env → Env → Env × Env
  split-locals xs env = cut (length xs ∸ length env) xs

  prefix-size : (xs ys : Env) → length (xs ++ ys) ≡ length ys + length xs
  prefix-size [] ys = sym (+-zero _)
  prefix-size (_ ∷ xs) ys = trans (cong suc (prefix-size xs ys)) (sym (+-suc _ _))

  difference : ∀ n m → (n + m) ∸ n ≡ m
  difference zero m = refl
  difference (suc n) m = difference n m

  separated : (xs ys : Env) → split-locals (xs ++ ys) ys ≡ (xs , ys)
  separated xs ys rewrite prefix-size xs ys | difference (length ys) (length xs) = join xs ys

  -- The classifier pass cannot change an actual binding.
  binding-values : ∀ ts xs {bs} → bindings ts xs ≡ hit bs → map fst bs ≡ xs
  binding-values ts [] refl = refl
  binding-values ts (x ∷ xs) eq with local-type ts x | bindings ts xs in rest | eq
  ... | miss | _ | ()
  ... | hit _ | miss | ()
  ... | hit _ | hit _ | refl = cong (x ∷_) (binding-values ts xs rest)

  reconnect : ∀ n (xs : Env) → fst (cut n xs) ++ snd (cut n xs) ≡ xs
  reconnect zero xs = refl
  reconnect (suc n) [] = refl
  reconnect (suc n) (x ∷ xs) = cong (x ∷_) (reconnect n xs)

module Compare {fuel} {q : Source} {c : Constructor} (s : Review.Site fuel q c) where
  open Review.Site s hiding (bindings)

  -- Read the declaration before specializing. If two type slots both
  -- receive the same projection, the instantiated domains alone cannot
  -- say which of the two was used in the original declaration.
  record Applied (j : ℕ) (is : List ℕ) (written live : List T.Pattern) : Set where
    constructor applied
    field
      spine : motive ≡ projected-spine (abstract-name (4 + j)) is
      header : written ≡ live
      {xs ts} : List Code
      values : project-all field-codes is ≡ hit xs
      types : project-all domains is ≡ hit ts
      supplies : Sp.specialize (T.prefix [] []) (map T.ordinary live) xs ≡ hit (T.prefix [] xs , ts)

    module After (σ : ℕ ⊎ ℕ → Code) where
      open Sp.Under σ
      inputs : project-all (map act field-codes) is ≡ hit (map act xs)
      inputs = Project.under σ field-codes is values

      classifiers : project-all (map act domains) is ≡ hit (map act ts)
      classifiers = Project.under σ domains is types

      typed : Sp.specialize (T.prefix [] []) (map slot (map T.ordinary written)) (map act xs) ≡
        hit (T.prefix [] (map act xs) , map act ts)
      typed rewrite header = trans (commute (T.prefix [] []) (map T.ordinary live) xs) (cong image supplies)

  -- The projection exported by Rust currently covers ordinary explicit
  -- argument lists. The call judgment also handles implicit arguments.
  trace : Choice (List Visit)
  trace with T.implicit callee
  ... | _ ∷ _ = miss
  ... | [] = do
    _ , ts ← Sp.specialize (T.prefix [] []) (T.telescope callee) operands
    ss ← classify infer operands
    t ← T.inst [] operands (T.result callee)
    visits operator arguments t expected arguments ss ts

  private
    caller = Review.caller fuel q c

    collect : Env × Env → Choice (Report × Env)
    collect (xs , rest) = do
      bs ← bindings domains xs
      vs ← trace
      hit (report path scrutinee domains bs vs verdict , rest)

  -- Rebuild the report from the selected site alone. Returning the
  -- remaining environment lets us require the original caller without
  -- deciding equality of closures.
  replay : Choice (Report × Env)
  replay = collect (split-locals locals caller)

  record Agrees (r : Report) : Set where
    constructor agrees
    field
      chosen : path ≡ Report.route r
      discriminant : scrutinee ≡ Report.subject r
      telescope : domains ≡ Report.classifiers r
      lexical : locals ≡ map fst (Report.locals r) ++ caller
      typed : bindings domains (map fst (Report.locals r)) ≡ hit (Report.locals r)
      calls : trace ≡ hit (Report.checks r)
      decision : verdict ≡ Report.success r

    -- The verdict is justified by the call solver, independently of
    -- the pointwise equality tests used in the diagnostic trace.
    proof : Report.success r ≡ true → Check.Derivation
    proof e = accept (trans decision e)

    refutation : Report.success r ≡ false → ¬ Check.Derivation
    refutation e = reject (trans decision e)

    recovered : replay ≡ hit (r , caller)
    recovered = trans (cong collect boundary) fields′
      where
      xs = map fst (Report.locals r)
      boundary : split-locals locals caller ≡ (xs , caller)
      boundary = trans (cong (λ ys → split-locals ys caller) lexical) (separated xs caller)

      fields′ : collect (xs , caller) ≡ hit (r , caller)
      fields′ rewrite typed | calls | decision | chosen | discriminant | telescope = refl

  unique : ∀ {r r′} → Agrees r → Agrees r′ → r ≡ r′
  unique a b = cong fst (T.inj (trans (sym (Agrees.recovered a)) (Agrees.recovered b)))

  -- One comparison with the recovered record gives all seven checks.
  certify : ∀ {r} → replay ≡ hit (r , caller) → Agrees r
  certify eq with split-locals locals caller in parts | eq
  ... | xs , _ | p with bindings domains xs in h | trace in t | p
  ...   | miss | _ | ()
  ...   | hit _ | miss | ()
  ...   | hit bs | hit vs | refl with binding-values domains xs h
  ...     | refl = agrees refl refl refl lexical h t refl
    where
    lexical = trans (sym (reconnect (length locals ∸ length caller) locals))
      (cong (λ u → fst u ++ snd u) parts)
