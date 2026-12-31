{-# OPTIONS --safe --without-K --two-level #-}

-- Relate the callback on an open machine branch to the curried kernel
-- function on the same telescope. A field can encode a type, a proof,
-- or a closure. Its encoding need not be injective or even observable.
open import Inference.Program.Syntax

module Cartesian.ProgramElimination {Name : Set} (D : Language.Program Name) where

open import Foundation
open import Agda.Primitive using (SSetω)
open Language Name hiding (body; result)
open import Inference.Program.Machine D using (State; apply; Runs; return; _▷_; _↝_)
open import Inference.Program.Elimination D
open import Inference.Program.Motive D using (variables; Substitution; prefix; supplied)
import Inference.Program.Motive D as Q
open import Evidence.Decision using (Witness)
import Inference.Program.Substitution D as Sub
import Syntax as K
open K using (Ctx; _▻_; Sub; _[_]; _⟨_⟩; Tm; single)
import Model as M
import Kernel.Pattern as P
import Cartesian.ProgramSignature D as Sig
import Kernel.Spine as S

private
  variable
    i j k g d e r : Level
    Γ : Ctx g
    Δ : Ctx d
    A : K.Ty Γ i
    B : K.Ty (Γ ▻ A) j
    n : ℕ
    s : State

Codec : ∀ {g i} {Γ : Ctx g} → K.Ty Γ i → Set (g ⊔ i)
Codec {Γ = Γ} A = ∀ γ → M.interpret A γ → Value

data Codecs : ∀ {g i d} {Γ : Ctx g} {A : K.Ty Γ i} {Δ : Ctx d} → P.Fields Γ A Δ → SSetω where
  vacant : Codecs (P.vacant {Γ = Γ})
  end′ : Codec A → Codecs (P.last {A = A})
  next : ∀ {h : P.Fields (Γ ▻ A) B Δ} → Codec A → Codecs h → Codecs (P.more h)

encode : {h : P.Fields Γ A Δ} → Codecs h → M.Env Δ → Env
encode vacant δ = []
encode (end′ f) (γ , a) = f γ a ∷ []
encode (next {h = h} f fs) δ =
  let γ , a = M.substitute (P.drop h) δ
  in f γ a ∷ encode fs δ

width : {h : P.Fields Γ A Δ} (fs : Codecs h) (δ : M.Env Δ) → P.arity h ≡ length (encode fs δ)
width vacant δ = refl
width (end′ f) δ = refl
width (next f fs) δ = cong suc (width fs δ)

-- A value realizes a curried function when each individual application
-- runs and supplies the rest of the function at the extended context.
-- No premise mentions the source match or the kernel eliminator.
Relation : ∀ {g i} {Γ : Ctx g} → K.Ty Γ i → ∀ r → Set (g ⊔ i ⊔ lsuc r)
Relation {Γ = Γ} A r = ∀ γ → M.interpret A γ → Value → Set r

Function : {A : K.Ty Γ i} {h : P.Fields Γ A Δ} (fs : Codecs h)
  (C : K.Ty Δ k) → Relation C r → Relation (P.arrows h C) (i ⊔ r)
Function vacant C R γ u v = R γ u v
Function (end′ f) C R γ u v = ∀ a → Σ Value λ y → Runs (apply v (f γ a)) y × R (γ , a) (u a) y
Function (next f fs) C R γ u v = ∀ a → Σ Value λ y →
  Runs (apply v (f γ a)) y × Function fs C R (γ , a) (u a) y

feed : {h : P.Fields Γ A Δ} (fs : Codecs h) {C : K.Ty Δ k} (R : Relation C r)
  (f : Tm Γ (P.arrows h C)) (δ : M.Env Δ) (v : Value) →
  let γ = M.substitute (P.drop h) δ
  in Function fs C R γ (M.sound f γ) v →
     Σ Value λ y → Applies v (encode fs δ) y × R δ (M.sound (P.invoke h {D = C} f) δ) y
feed vacant R f δ v h = v , ready , h
feed (end′ g) R f (γ , a) v h with h a
... | y , p , q = y , more p ready , q
feed (next {h = h} g fs) R f δ v k with k (snd (M.substitute (P.drop h) δ))
... | y , p , q with feed fs R (K.apply-top f) δ y q
...   | z , ps , e = z , more p ps , e

-- A field-only leaf does not require any implementation hypothesis.
-- Evaluate its codec at the selected binder, with the original prefix.
read-at : {h : P.Fields Γ A Δ} {C : K.Ty Δ k} (fs : Codecs h) (p : P.Position h n C) →
  Relation C lzero
read-at (end′ f) P.sole (γ , _) a v = f γ a ≡ v
read-at (next {h = h} f fs) (P.first _) δ a v = f (fst (M.substitute (P.drop h) δ)) a ≡ v
read-at (next f fs) (P.later p) δ a v = read-at fs p δ a v

lookup : {h : P.Fields Γ A Δ} {C : K.Ty Δ k} (fs : Codecs h) (p : P.Position h n C)
    (δ : M.Env Δ) (σ : Substitution) →
  read-at fs p δ (M.sound (P.project p) δ) (prefix (encode fs δ) σ n)
lookup (end′ f) P.sole (γ , a) σ = refl
lookup (next f fs) (P.first _) δ σ = refl
lookup (next f fs) (P.later p) δ σ = lookup fs p δ σ

private
  transport : ∀ {i j r} {X : Set i} {Y : X → Set j}
      (R : (x : X) → Y x → Value → Set r) {x y u v} (p : x ≡ y) →
      R x u v → R y (subst Y p u) v
  transport R refl h = h

module Projection {g i d k n} {Γ : Ctx g} {A : K.Ty Γ i} {Δ : Ctx d}
    {h : P.Fields Γ A Δ} {C : K.Ty Δ k} (fs : Codecs h) (p : P.Position h n C)
    {s : State} (leaf : Selection s) (op : Selection.operator leaf ≡ neutral n)
    (args : Selection.arguments leaf ≡ []) where
  open Selection leaf using (operator; arguments; finishes; converts)
  open P.Project p public

  module After {e} {Ω : Ctx e} (τ : Sub Ω Γ) {x : Tm Γ A} (a : S.Expansion x)
      (η : M.Env Ω) (σ : Substitution) where
    open Apply τ a public
    δ = M.substitute (P.split h) (M.substitute (single x K.∘ τ) η)
    inputs = prefix (encode fs δ) σ
    output = inputs n

    private
      gives : Applies (Sub.val inputs operator) (Sub.env inputs arguments) output
      gives = actual-arguments (cong (Sub.val inputs) op) (cong (Sub.env inputs) args) ready

    runs = finishes inputs gives
    conversion = converts inputs gives
    preserves : read-at fs p δ (M.sound actual η) output
    preserves = subst (λ u → read-at fs p δ u output)
      (sym (cong (λ f → f η) sound)) (lookup fs p δ σ)

-- Separate the order of the actual operands from the order in which
-- the scrutinee is opened. Both constructions below derive this record
-- from a curried kernel function and its ordinary pointwise relation.
record Application {g i d k r} {Γ : Ctx g} {A : K.Ty Γ i} {Δ : Ctx d}
    {h : P.Fields Γ A Δ} (fs : Codecs h) (C : K.Ty (Γ ▻ A) k) (R : Relation C r) (args : Env) : SSetω where
  constructor application
  field
    branch : Tm Δ (C [ P.pack h ])
    Ready : M.Env Γ → Value → Set (i ⊔ r)
    operands : M.Env Δ → Env
    positions : ∀ δ σ → Sub.env (prefix (encode fs δ) σ) args ≡ operands δ
    apply-at : ∀ δ v → Ready (M.substitute (P.drop h) δ) v →
      Σ Value λ y → Applies v (operands δ) y × R (M.substitute (P.pack h) δ) (M.sound branch δ) y

in-order : {h : P.Fields Γ A Δ} (fs : Codecs h) (C : K.Ty (Γ ▻ A) k) (R : Relation C r)
    (f : Tm Γ (P.arrows h (C [ P.pack h ]))) → Application fs C R (variables 0 (P.arity h))
in-order {h = h} fs C R f = application (P.invoke h {D = C [ P.pack h ]} f)
  (λ γ → Function fs (C [ P.pack h ]) local γ (M.sound f γ)) (encode fs)
  (λ δ σ → trans (cong (λ n → Sub.env (prefix (encode fs δ) σ) (variables 0 n)) (width fs δ))
    (supplied (encode fs δ) σ)) (feed fs {C = C [ P.pack h ]} local f)
  where
  local = λ δ → R (M.substitute (P.pack h) δ)

-- Feed one telescope and return a related result. It can be another
-- function, waiting for the fields that depend on this whole payload.
module Supply {g i d k r} {Γ : Ctx g} {A : K.Ty Γ i} {Δ : Ctx d}
    {h : P.Fields Γ A Δ} {fs : Codecs h} {C : K.Ty (Γ ▻ A) k} {R : Relation C r}
    {vs : Env} (action : Application fs C R vs) where
  open Application action public using (Ready; operands; positions)
  open P.Eliminate h C (Application.branch action) K.same public

  module AtValue (ρ : M.Env (Γ ▻ A)) (v : Value) (ok : Ready (fst ρ) v) where
    private
      δ = M.substitute (P.split h) ρ
      answer = Application.apply-at action δ v (subst (λ γ → Ready γ v) (sym (P.outer h ρ)) ok)

    output = fst answer
    given : Applies v (operands δ) output
    given = fst (snd answer)
    preserves : R ρ (M.sound body ρ) output
    preserves = subst (λ u → R ρ u output) (sym (at-environment ρ))
      (transport {Y = M.interpret C} R (P.rebuilds h ρ) (snd (snd answer)))

-- The payload may introduce the type of the next argument. Specialize
-- the remaining function at the *whole* payload before supplying the
-- second telescope. The two runs concatenate in application order.
module Successive {g i j d e k r} {Γ : Ctx g} {A : K.Ty Γ i} {Δ : Ctx d}
    {B : K.Ty (Γ ▻ A) j} {Ω : Ctx e} {h : P.Fields Γ A Δ} {u : P.Fields (Γ ▻ A) B Ω}
    (fs : Codecs h) (gs : Codecs u) (C : K.Ty (Γ ▻ A ▻ B) k) (R : Relation C r) where
  inner = C [ P.pack u ]
  waiting = P.arrows u inner
  parent = Function gs inner (λ ξ → R (M.substitute (P.pack u) ξ))
  signature = P.arrows h (waiting [ P.pack h ])
  values : M.Env (Γ ▻ A ▻ B) → Env
  values = λ ρ → encode fs (M.substitute (P.split h) (fst ρ)) ++ encode gs (M.substitute (P.split u) ρ)

  module With (f : Tm Γ signature) where
    module Prefix = Supply (in-order fs waiting parent f) using (body; Ready; on-fields; module AtValue)
    module Suffix = Supply (in-order gs C R Prefix.body) using (body; on-fields; module AtValue)
    open Prefix using (Ready) public
    open Suffix using (body) public

    module Apply (ρ : M.Env (Γ ▻ A ▻ B)) (v : Value) (ok : Ready (fst (fst ρ)) v) where
      private
        module Start = Prefix.AtValue (fst ρ) v ok
        module Finish = Suffix.AtValue ρ Start.output Start.preserves
      open Finish public using (output; preserves)
      gives : Applies v (values ρ) output
      gives = apply-more Start.given Finish.given

  -- Start instead with any term checked in the expanded branch.
  -- Closing the two groups and supplying them in sequence preserves
  -- that term at every field assignment, including proof fields.
  module FromFields {D′ : K.Ty Ω k} (b : Tm Ω D′) (p : D′ K.≈ inner) where
    private
      module Tail = P.Eliminate u C b p using (callback; callback-β; body; on-fields)
      module Head = P.Eliminate h waiting (Tail.callback ⟨ P.pack h ⟩) K.same using (callback; callback-β)
    open Head using (callback) public
    module Built = With callback

    supplied-head : ∀ ρ → M.sound Built.Prefix.body ρ ≡ M.sound Tail.callback ρ
    supplied-head ρ = subst (λ ζ → M.sound Built.Prefix.body ζ ≡ M.sound Tail.callback ζ)
      (P.rebuilds h ρ) (trans (Built.Prefix.on-fields δ) (cong (λ f → f δ) (M.computation Head.callback-β)))
      where
      δ = M.substitute (P.split h) ρ

    supplied-both : ∀ ξ → M.sound Built.body (M.substitute (P.pack u) ξ) ≡ M.sound (K.cast p b) ξ
    supplied-both ξ = trans (Built.Suffix.on-fields ξ)
      (trans (P.invoke-at u {D = inner} Built.Prefix.body Tail.callback ξ
        (supplied-head (M.substitute (P.drop u) ξ))) (cong (λ f → f ξ) (M.computation Tail.callback-β)))

    restored : ∀ ρ → M.sound Built.body ρ ≡ M.sound Tail.body ρ
    restored ρ = subst (λ ζ → M.sound Built.body ζ ≡ M.sound Tail.body ζ)
      (P.rebuilds u ρ) (trans (supplied-both ξ) (sym (Tail.on-fields ξ)))
      where
      ξ = M.substitute (P.split u) ρ

    -- This is the relation of the original branch, specialized to the
    -- same caller as the completed sequence of machine applications.
    module AtCaller (ρ : M.Env (Γ ▻ A ▻ B)) (v : Value) (ok : Built.Ready (fst (fst ρ)) v) where
      module Resumed = Built.Apply ρ v ok
      open Resumed public using (output; gives)
      preserves = subst (λ y → R ρ y output) (restored ρ) Resumed.preserves

-- Entry point for an actual resolved match. The parser supplies q and
-- the constructor telescope. The machine, call derivation and kernel
-- must agree on the positions. No separately supplied branch term.
module Source {fuel : ℕ} (q : Q.Source) (c : Q.Constructor)
    (found : Witness (Q.Review.inspect fuel q c))
    (ok : Q.Review.Found.verdict fuel q c found ≡ true) where
  module Site = Q.Review.Found fuel q c found
  module Typing = Site.Accepted ok
  open Q.Constructor c using (types)

  module Fields {g} {Γ : Ctx g} (schema : Sig.Layout Γ types) where
    open Sig.Layout schema renaming (subject to Carrier; telescope to h; signature to declared)
    size = Sig.size declared

    module Select (fs : Codecs h) (n : ℕ) (bound : P.Index n (length types))
        (target : Q.projection n types ≡ hit Site.motive)
        (op : Site.operator ≡ neutral n) (args : Site.arguments ≡ []) where
      field-type = Site.projected n target
      slot = P.locate h (Sig.position declared bound)
      open Projection fs (P.Located.position slot) Site.branch op args public

-- Interchange of two independent operands. The result of the callback
-- can still depend on *both*, in their original order. The same exchange
-- is used for its result type and the application of the function.
reversed = neutral 1 ∷ neutral 0 ∷ []

module Exchange {g i j k r x y} {Γ : Ctx g} {A : K.Ty Γ i} {B : K.Ty Γ j}
    (a : Sig.Field 0 x A) (b : Sig.Field 0 y B)
    (u : Codec A) (v : Codec B) (C : K.Ty (Γ ▻ K.Σ A (B [ K.wk ])) k) (R : Relation C r) where
  original = Sig.layout (Sig.more a (Sig.last (Sig.weaken b)))
  swapped′ = Sig.layout (Sig.more b (Sig.last (Sig.weaken a)))
  h = Sig.Layout.telescope original
  h′ = Sig.Layout.telescope swapped′
  fs : Codecs h
  fs = next u (end′ (λ ρ → v (fst ρ)))
  fs′ : Codecs h′
  fs′ = next v (end′ (λ ρ → u (fst ρ)))

  result = C [ P.pack h ]
  target′ = result [ K.exchange B A ]
  local : Relation target′ r
  local δ = R (M.substitute (P.pack h) (M.substitute (K.exchange B A) δ))

  action : Tm Γ (P.arrows h′ target′) → Application fs C R reversed
  action f = application (K.cast (K.sub-exchange result) (P.invoke h′ {D = target′} f ⟨ K.exchange A B ⟩))
    (λ γ → Function fs′ target′ local γ (M.sound f γ))
    (λ δ → encode fs′ (M.substitute (K.exchange A B) δ)) (λ δ σ → refl)
    (λ δ → feed fs′ local f (M.substitute (K.exchange A B) δ))
