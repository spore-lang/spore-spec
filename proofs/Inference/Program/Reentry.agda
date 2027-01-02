{-# OPTIONS --safe --without-K #-}

-- Check the inferred result index of a recursive call against the
-- declaration instantiated with that call's whole argument telescope.
-- An argument need not occur in the result. It still has a typing
-- derivation and a run in precisely the selected lexical environment.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
import Inference.Program.Replay as R
import Inference.Program.Operands as O
import Inference.Program.Transparency as T

module Inference.Program.Reentry {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m) (boundary : T.Access D)
    (typed : R.Review.Typed m D direct q) where

module Q = R.Query q
open Language (Fin m)
open import Inference.Program.Frames D direct q using
  (Leaf; module Leaf; Scope; module Scope; Instance; module Instance; ArgumentsAt; module ArgumentsAt; module Measure)
open import Inference.Program.Machine D using (run; _▷_; _↝_; return; unique)
open import Inference.Program.Typing D direct using (Arguments; Has)
open import Inference.Program.Telescope D using (Evaluated)
open import Inference.Program.Rank D using (Envs; base)
open import Inference.Program.Continuation D using (Finishes)
open R.Review.Typed typed using (module Total; lhs-ok)
import Inference.Program.Substitution D as S
import Inference.Program.Facts D as Facts
open import Data.Decision using (position?)
open import Evidence.Decision using (Witness; extract)
open import Inference.Program.Check D direct using (arguments)
open import Inference.Program.Returns (Fin m) using (Action; emit; recur; unread; block)

private
  _>>=_ = then-match

  Steps : Term → Env → Value → Set
  Steps t ρ v = (run t ρ ▷ []) ↝ (return v ▷ [])

  -- Instantiate a single open conversion under the concrete slots
  -- of the selected row. It may use any fact established on that route.
  module Compare {Γ} (s : Scope Γ) (fuel : ℕ) (x : Term) (α : Env) (y : Term) (β : Env) where
    module J = Facts.Compare boundary (Scope.facts s) fuel
      (run x α ▷ []) (run x α ▷ []) (run y β ▷ [])

    accept : Choice J.Claim
    accept with J.examine position? fuel
    ... | hit (yes p , yes r) = hit (p , r)
    ... | _ = miss

    sound : J.Claim → ∀ {γ ρ ξ η v} (i : Instance s γ ρ) →
      S.env (Instance.slots i) α ≡ ξ → S.env (Instance.slots i) β ≡ η →
      Finishes (run x ξ ▷ []) → Steps y η v → Steps x ξ v
    sound ok {v = v} i e f h p =
      let open Instance i
          a = subst (λ ρ → Finishes (run x ρ ▷ [])) (sym e) h
          z = subst (λ ρ → Steps y ρ v) (sym f) p
          r = J.enough slots valid (a , a , v , z)
      in subst (λ ρ → Steps x ρ v) e (fst (J.finish ok slots r z))

-- Evaluate both indices. The inherited family needs equality at
-- the new data. For [j => F(i)] the application instead uses the i
-- evaluated at this leaf, irrespective of the callee's raw index.
Specializes : O.Pull → Leaf → List Term → Set
Specializes a c ts = ∀ {n γ ρ ξ xs ys v w} → Instance (Leaf.frame c) γ ρ →
  Envs n (Leaf.lexical c) ρ ξ → Evaluated ρ Q.types ts xs → Envs base Q.Γ xs ys →
  Steps (Leaf.argument c) ρ v → Steps Q.left-end xs w → O.project a v w ≡ v

verify : ∀ a c {ts} → Arguments miss (Leaf.lexical c) ts Q.types → Choice (Specializes a c ts)
verify O.constant c h = hit λ _ _ _ _ _ _ → refl
verify O.inherit c h = do
  b ← Measure.arguments boundary (Leaf.allowance c) typed (Leaf.frame c) h
  let open ArgumentsAt b
      module J = Compare final (Leaf.allowance c) Q.left-end vector (Leaf.argument c) (Scope.locals final)
  ok ← J.accept
  hit λ i local args assigned p r →
    let j , eq , _ = instantiate i local args
    in unique r (J.sound ok j eq (Instance.locals-ok j) (Total.terminates lhs-ok assigned) p)

-- For Id the two endpoints need not convert to one another while the
-- call is open. The second endpoint has its own backward simulation.
-- It meets the first exactly at the argument of the final refl.
module Endpoint (t : Term) (well : Has miss Q.Γ t Q.carrier) where
  End : Leaf → Set
  End c = ∀ {γ η ρ v} → Instance (Leaf.frame c) γ ρ → Envs base Q.Γ γ η →
    Steps (Leaf.argument c) ρ v → Steps t γ v

  Step : Leaf → List Term → Set
  Step c ts = ∀ {n γ η ρ ξ xs v} → Instance (Leaf.frame c) γ ρ → Envs base Q.Γ γ η →
    Envs n (Leaf.lexical c) ρ ξ → Evaluated ρ Q.types ts xs → Steps t xs v → Steps t γ v

  Law : Leaf → Action → Set
  Law c (unread _) = ⊥
  Law c (block _) = ⊥
  Law c emit = End c
  Law c (recur ts _) = Step c ts

  -- A direct result uses the displayed argument of refl. A call uses
  -- the right side of the declaration in the new argument environment.
  -- Keep the actual open comparison, not just its semantic consequence.
  record Index (c : Leaf) (a : Action) : Set where
    constructor index
    field
      scope : Scope (Leaf.lexical c)
      operand : Term
      actuals : Env
    module Test = Compare scope (Leaf.allowance c) t (Scope.inputs scope) operand actuals
    module J = Test.J
    field
      transfer : J.Left → Law c a

  inspect : ∀ c a → Choice (Index c a)
  inspect c (unread _) = miss
  inspect c (block _) = miss
  inspect c emit = hit (index s (Leaf.argument c) (Scope.locals s)
    (λ p i e → J.sound (p , p) i (Instance.caller-ok i) (Instance.locals-ok i) (Total.terminates well e)))
    where
    s = Leaf.frame c
    module J = Compare s (Leaf.allowance c) t (Scope.inputs s) (Leaf.argument c) (Scope.locals s)
  inspect c (recur ts _) = do
    h ← arguments miss (Leaf.lexical c) ts Q.types
    b ← Measure.arguments boundary (Leaf.allowance c) typed (Leaf.frame c) h
    let open ArgumentsAt b
        module J = Compare final (Leaf.allowance c) t (Scope.inputs final) t vector
    hit (index final t vector λ p i e local args r →
      let j , eq , _ = instantiate i local args
      in J.sound (p , p) j (Instance.caller-ok j) eq (Total.terminates well e) r)

  question : ∀ c → Choice (Index c (Leaf.action c))
  question c = inspect c (Leaf.action c)

  private
    Holds : ∀ {c a} → Choice (Index c a) → Set
    Holds p = Σ (Witness p) λ w → Index.J.Left (extract p w)

    decide : ∀ {c a} (p : Choice (Index c a)) → ℕ → Choice (Dec (Holds p))
    decide miss _ = miss
    decide (hit i) n with Index.J.examine i position? n
    ... | miss = miss
    ... | hit (yes p , _) = hit (yes (tt , p))
    ... | hit (no bad , _) = hit (no λ { (tt , p) → bad p })

  Claim : Leaf → Set
  Claim c = Holds (question c)

  examine : ∀ c → ℕ → Choice (Dec (Claim c))
  examine c = decide (question c)

  sound : ∀ c → Claim c → Law c (Leaf.action c)
  sound c (w , p) = Index.transfer (extract (question c) w) p
