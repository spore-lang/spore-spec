{-# OPTIONS --safe --without-K --two-level #-}

-- Assemble the selected applications into one open eliminator. The
-- caller supplies the behavior of its parameters, never a run or a
-- conversion of the match. The same parameters serve every payload.
open import Inference.Program.Syntax

module Cartesian.ProgramBranches {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name using (Term; Env; Value; neutral; flag)
open import Inference.Program.Machine D using (run; return; _▷_; _↝_; stop; meet)
open import Inference.Program.Conversion D using (via)
open import Evidence.Decision using (Witness)
open import Data.Decision using (All)
import Inference.Program.Readback Name as Read
import Inference.Program.Instantiation D as Instance
open import Inference.Program.Elimination D using (Applies; ready; actual-arguments)
import Inference.Program.Motive D as Q
import Inference.Program.Substitution D as Sub
import Cartesian.ProgramElimination D as E
import Cartesian.ProgramSignature D as S
import Kernel.Pattern as P
import Kernel.Spine as Spine
import Cartesian.ProgramGoal D as G
import Kernel.Branch as B
import Syntax as K
import Model as M
import Arithmetic.Primitive as Bit
open K using (Ctx; _▻_; Tm; _[_]; _⟨_⟩)
open S.Layout using (telescope; subject; signature)
open Q using (variables; Source; Constructor; Substitution; form; alternative; boolean)

private
  variable
    g d k r : Level
    Γ : Ctx g
    Δ : Ctx d

record Outcome (t : Term) (xs : Env) (R : Value → Set r) : Set r where
  constructor returns
  field
    output : Value
    runs : ∀ k → (run t xs ▷ k) ↝ (return output ▷ k)
    preserves : R output
  conversion = λ k → via (meet (runs k) stop)

-- This is the original caller of the source function, with the entire
-- subject in slot zero. No new free variable is introduced for a branch.
caller : Source → Substitution → Value → Env
caller q σ v = v ∷ Sub.env σ (variables 0 (length (Source.parameters q)))

-- The fields instantiating the call derivation are the ones making
-- this exact machine input. Reading them back is optional. In
-- particular the callback tail can contain closures throughout.
record Evaluation (fuel : ℕ) (q : Source) (σ : Substitution) (v : Value) (R : Value → Set r) : Set r where
  constructor evaluated
  field
    {c} : Constructor
    site : Q.Review.Site fuel q c
    typed : Q.Review.Site.Check.Derivation site
    supplied : Env
    count : length (Constructor.types c) ≡ length supplied
    rebuilt : Q.make (Constructor.head c) supplied ≡ v
    observation : Outcome (Source.term q) (caller q σ v) R
  open Outcome observation public

  module Readable (visible : All Read.Data supplied) where
    open Instance.Checked site typed supplied count visible σ public
      using (source-fields; source-subject; source-arguments; actual-motive; fields-after; converted)
    received = trans (sym (cong Q.quote-one rebuilt)) source-subject

-- Recover the exact type application written at the result, including
-- its argument spine. The same observed run supplies the value even
-- when neither the scrutinee nor its type has been normalized.
module Presented {g i d k r e p fuel q σ input} {Γ : Ctx g} {A : K.Ty Γ i} {Δ : Ctx d} {Θ : Ctx e}
    {h : P.Fields Γ A Δ} {C : K.Ty (Γ ▻ A) k} (origin : G.Read.Form h p C)
    (R : E.Relation C r) (τ : K.Sub Θ Γ) (η : M.Env Θ) (s : Tm Γ A)
    {b : Tm Θ (C [ K.single s ] [ τ ])} (step : Spine.Expansion b) where
  private
    ρ : M.Env (Γ ▻ A)
    ρ = M.substitute τ η , M.sound s (M.substitute τ η)
    judgment = Evaluation fuel q σ input (R ρ (M.sound b η))

  -- Keep the derivation abstract at each use. Expanding the type of
  -- a cast here would recheck every argument of a dependent family
  -- even for a caller asking only for the machine conversion.
  record Verified : Set r where
    constructor verified
    field
      answer : judgment
    open G.Read.Return h origin τ s step public
    private module V = Evaluation answer

    restored : Outcome (Source.term q) (caller q σ input) (R ρ (M.sound (K.cast agrees written) η))
    restored = returns V.output V.runs (subst (λ v → R ρ v V.output)
      (sym (cong (λ f → f η) sound)) V.preserves)

  result : judgment → Verified
  result = verified

-- Enter a selected callback once. The operand vector can be all
-- fields, a permutation, or the result of successive applications.
-- Only its equality with the actual source operands is required.
module Invocation {fuel q c} (found : Witness (Q.Review.inspect fuel q c))
    (accepted : Q.Review.Found.verdict fuel q c found ≡ true)
    (parameter : ℕ)
    (op : Q.Review.Found.operator fuel q c found ≡ neutral (length (Constructor.types c) + parameter)) where
  private
    module Site = Q.Review.Found fuel q c found
    open Constructor c using (types)

  resume : ∀ xs → length types ≡ length xs → (σ : Substitution) → ∀ {ys v} →
    Sub.env (Q.prefix xs σ) Site.arguments ≡ ys → Applies (σ parameter) ys v → ∀ k →
    (run (Source.term q) (caller q σ (Q.make (Constructor.head c) xs)) ▷ k) ↝ (return v ▷ k)
  resume xs n σ {v = v} operands h k = subst (λ ys → (run (Source.term q) ys ▷ k) ↝ (return v ▷ k))
    (Q.Review.replace fuel q c xs n σ)
    (Site.finishes ξ (actual-arguments operator operands h) k)
    where
    ξ = Q.prefix xs σ
    operator : Sub.val ξ Site.operator ≡ σ parameter
    operator = trans (cong (Sub.val ξ) op)
      (trans (cong (λ m → ξ (m + parameter)) n) (Q.outside xs σ parameter))

  evaluate : ∀ {r} {R : Value → Set r} xs → length types ≡ length xs → (σ : Substitution) → ∀ {ys v} →
    Sub.env (Q.prefix xs σ) Site.arguments ≡ ys → Applies (σ parameter) ys v → R v →
    Evaluation fuel q σ (Q.make (Constructor.head c) xs) R
  evaluate xs n σ positions h related = evaluated Site.evidence (Site.accept accepted) xs n refl
    (returns _ (resume xs n σ positions h) related)

  module Under {g k r} {Γ : Ctx g} (layout : S.Layout Γ types) (fs : E.Codecs (telescope layout))
      (C : K.Ty (Γ ▻ subject layout) k) (R : E.Relation C r) {vs}
      (action : E.Application fs C R vs) (args : Site.arguments ≡ vs) where
    open E.Supply action public using (Ready; body; module Apply; module AtValue)
    shape′ = telescope layout
    values : M.Env (Γ ▻ subject layout) → Env
    values ρ = E.encode fs (M.substitute (P.split shape′) ρ)

    input : M.Env (Γ ▻ subject layout) → Value
    input ρ = Q.make (Constructor.head c) (values ρ)

    module Realize (γ : M.Env Γ) (σ : Substitution) (ok : Ready γ (σ parameter)) where
      deliver : ∀ x → Evaluation fuel q σ (input (γ , x))
        (R (γ , x) (M.sound body (γ , x)))
      deliver x =
        let ρ = γ , x
            δ = M.substitute (P.split shape′) ρ
            module Call = AtValue ρ (σ parameter) ok
            arity = trans (sym (S.size (signature layout))) (E.width fs δ)
            positions = trans (cong (Sub.env (Q.prefix (values ρ) σ)) args) (E.Application.positions action δ σ)
        in evaluate (values ρ) arity σ positions Call.given Call.preserves

    module AtSource {goal} (target : Source.target q ≡ Q.direct goal) (origin : G.Read.Form shape′ goal C)
        {e} {Θ : Ctx e} (τ : K.Sub Θ Γ) (η : M.Env Θ) {s : Tm Γ (subject layout)} (a : Spine.Expansion s)
        (σ : Substitution) (ok : Ready (M.substitute τ η) (σ parameter)) where
      private
        module Call = Apply τ a
        answer = Realize.deliver (M.substitute τ η) σ ok (M.sound s (M.substitute τ η))
      result = Presented.result origin R τ η s (Spine.expands Call.actual Call.agrees) answer

record Handler (fuel : ℕ) (q : Source) (c : Constructor) (goal : Q.T.Pattern) : Set where
  constructor handler
  field
    found : Witness (Q.Review.inspect fuel q c)
    accepted : Q.Review.Found.verdict fuel q c found ≡ true
    parameter : ℕ
  module Checked = E.Source {fuel} q c found accepted using (module Site; module Typing)
  open Checked.Site using (operator; arguments; callee) public
  open Constructor c using (types)
  field
    target : Source.target q ≡ Q.direct goal
    declared : callee ≡ Constructor.handler-type c goal
    op : operator ≡ neutral (length types + parameter)
    args : arguments ≡ variables 0 (length types)

  private module Call = Invocation {fuel} {q} {c} found accepted parameter op using (evaluate; module Under)

  resume-call : ∀ {r} {R : Value → Set r} xs → length types ≡ length xs → (σ : Substitution) → ∀ {v} →
    Applies (σ parameter) xs v → R v → Evaluation fuel q σ (Q.make (Constructor.head c) xs) R
  resume-call xs n σ = Call.evaluate xs n σ
    (trans (cong (Sub.env (Q.prefix xs σ)) args)
      (trans (cong (λ m → Sub.env (Q.prefix xs σ) (variables 0 m)) n) (Q.supplied xs σ)))

  module Interpret {g k r} {Γ : Ctx g} (layout : S.Layout Γ types) (fs : E.Codecs (telescope layout))
      (C : K.Ty (Γ ▻ subject layout) k) (R : E.Relation C r)
      (f : Tm Γ (P.arrows (telescope layout) (C [ P.pack (telescope layout) ]))) where
    open Call.Under layout fs C R (E.in-order fs C R f)
      (trans args (cong (variables 0) (sym (S.size (signature layout))))) public

  -- At a product match this entry point takes its result family from
  -- the checked source spine before interpreting the external callback.
  module Given {g k r} {Γ : Ctx g} (a : S.Layout Γ types)
      {C : K.Ty (Γ ▻ subject a) k} (origin : G.Read.Form (telescope a) goal C)
      (fs : E.Codecs (telescope a)) (R : E.Relation C r)
      (f : Tm Γ (P.arrows (telescope a) (C [ P.pack (telescope a) ]))) where
    module Observed = Interpret.AtSource a fs C R f target origin using (result)

-- The same transposition acts on every mention of an operand in
-- the source goal. The kernel uses it on the whole dependent result.
module Exchange {fuel} (q : Source) {x y} (goal : Q.T.Pattern) (n : ℕ)
    (found : Witness (Q.Review.inspect fuel q (form Q.product′ (x ∷ y ∷ []))))
    (ok : Q.Review.Found.verdict fuel q (form Q.product′ (x ∷ y ∷ [])) found ≡ true) where
  private
    ctor = form Q.product′ (x ∷ y ∷ [])
    module Site = Q.Review.Found fuel q ctor found
    rebuilt = Q.T.result (Constructor.handler-type ctor goal)
    exchanged-type = Q.T.fn [] (y ∷ x ∷ []) (Q.Sp.exchange rebuilt)

  same-result = λ u v → Q.Sp.exchanged [] u v rebuilt

  module Checked {g i j k r} {Γ : Ctx g} {A : K.Ty Γ i} {B′ : K.Ty Γ j}
      (a : S.Field 0 x A) (b : S.Field 0 y B′)
      (target : Source.target q ≡ Q.direct goal) (declared : Site.callee ≡ exchanged-type)
      (op : Site.operator ≡ neutral (2 + n)) (args : Site.arguments ≡ E.reversed)
      {C : K.Ty (Γ ▻ K.Σ A (B′ [ K.wk ])) k}
      (origin : G.Read.Form (P.more {A = A} {B = B′ [ K.wk ]} P.last) goal C)
      (u : E.Codec A) (v : E.Codec B′) (R : E.Relation C r) where
    private
      module Swap = E.Exchange a b u v C R
      module Invoke = Invocation {fuel} {q} {ctor} found ok n op using (module Under)
    module With (f : Tm Γ (P.arrows Swap.h′ Swap.target′)) =
      Invoke.Under.AtSource Swap.original Swap.fs C R (Swap.action f) args target origin using (result)

-- Both arms specialize the very same C. Either payload can have an
-- arbitrarily long telescope, including no fields at all.
module Cases {fuel goal q xs ys}
    (l : Handler fuel q (form (alternative left) xs) goal)
    (r′ : Handler fuel q (form (alternative right) ys) goal)
    {g k r} {Γ : Ctx g} (a : S.Layout Γ xs) (b : S.Layout Γ ys)
    {C : K.Ty (Γ ▻ K.Either (subject a) (subject b)) k} (origin : G.Read.Form P.last goal C)
    (fs : E.Codecs (telescope a)) (gs : E.Codecs (telescope b)) (R : E.Relation C r) where

  module A = B.Alternatives (telescope a) (telescope b) C
  module With (f : Tm Γ A.first) (g′ : Tm Γ A.second) where
    module L = Handler.Interpret l a fs A.L (λ ρ → R (M.substitute (K.at-left {A = subject a} (subject b)) ρ)) f
    module R′ = Handler.Interpret r′ b gs A.R (λ ρ → R (M.substitute (K.at-right {D = subject b} (subject a)) ρ)) g′
    open A.Branches f g′ public

    module AtCaller (γ : M.Env Γ) (σ : Substitution)
        (lf : L.Ready γ (σ (Handler.parameter l))) (rg : R′.Ready γ (σ (Handler.parameter r′))) where
      input = M.either-elim (λ _ → Value) (λ x → L.input (γ , x)) (λ y → R′.input (γ , y))

      -- Split only the interpreted input. In the kernel, a neutral
      -- scrutinee still has its full type and has not taken a branch.
      at-value = λ u → Evaluation fuel q σ (input u)
        (R (γ , u) (M.either-elim (λ v → M.interpret C (γ , v))
          (λ x → M.sound L.body (γ , x)) (λ y → M.sound R′.body (γ , y)) u))
      all : ∀ u → at-value u
      all = M.either-elim at-value (L.Realize.deliver γ σ lf) (R′.Realize.deliver γ σ rg)

    module After′ {d} {Δ : Ctx d} (τ : K.Sub Δ Γ) (η : M.Env Δ) (σ : Substitution) where
      γ = M.substitute τ η
      module Realized (lf : L.Ready γ (σ (Handler.parameter l))) (rg : R′.Ready γ (σ (Handler.parameter r′))) where
        open AtCaller γ σ lf rg
        eliminate : ∀ s → Evaluation fuel q σ (input (M.sound s γ))
          (R (γ , M.sound s γ) (M.sound (term s ⟨ τ ⟩) η))
        eliminate s = all (M.sound s γ)
        checked = λ s → Presented.result origin R τ η s (Spine.fixed {x = term s ⟨ τ ⟩}) (eliminate s)

-- A Boolean branch has no payload. Its parameter is already a value
-- of the specialized fibre. Use that same value, without adding a
-- fictitious unit argument to either source or kernel.
module Boolean {fuel goal q}
    (f : Handler fuel q (form (boolean false) []) goal)
    (t : Handler fuel q (form (boolean true) []) goal)
    {g k r} {Γ : Ctx g} {C : K.Ty (Γ ▻ K.Bool) k} (origin : G.Read.Form P.last goal C) (R : E.Relation C r)
    (l : Tm Γ (C [ K.single (K.bit false) ])) (h : Tm Γ (C [ K.single (K.bit true) ])) where

  term = K.bool-induction C l h
  false-arm = K.β-false C l h
  true-arm = K.β-true C l h

  module AtCaller (γ : M.Env Γ) (σ : Substitution) where
    value = Bit.elim (λ b → M.interpret C (γ , b)) (M.sound l γ) (M.sound h γ)

    at-value = λ b → Evaluation fuel q σ (flag b) (R (γ , b) (value b))

    private
      arm : ∀ b (a : Handler fuel q (form (boolean b) []) goal) →
        R (γ , b) (value b) (σ (Handler.parameter a)) → at-value b
      arm b a ok = Handler.resume-call a [] refl σ ready ok

    all : R (γ , false) (M.sound l γ) (σ (Handler.parameter f)) →
          R (γ , true) (M.sound h γ) (σ (Handler.parameter t)) → ∀ b → at-value b
    all a b = Bit.elim at-value (arm false f a) (arm true t b)

  module After {d} {Δ : Ctx d} (τ : K.Sub Δ Γ) (η : M.Env Δ) (σ : Substitution) where
    γ = M.substitute τ η
    eliminate : R (γ , false) (M.sound l γ) (σ (Handler.parameter f)) →
      R (γ , true) (M.sound h γ) (σ (Handler.parameter t)) → ∀ s →
      Evaluation fuel q σ (flag (M.sound s γ)) (R (γ , M.sound s γ) (M.sound (term s ⟨ τ ⟩) η))
    eliminate a b s = AtCaller.all γ σ a b (M.sound s γ)
    checked = λ a b s → Presented.result origin R τ η s (Spine.fixed {x = term s ⟨ τ ⟩}) (eliminate a b s)
