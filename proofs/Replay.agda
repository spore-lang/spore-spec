{-# OPTIONS --safe --without-K #-}

module Replay where

open import Foundation
open import Arithmetic.Integer using (ℤ; pos; neg)
import Arithmetic.Euclidean as D
import Arithmetic.Primitive as P
import Effects.Activation as Activation
import Effects.Projection as Projection
import Effects.Tree as E
import Effects.Scoped as Q
import Effects.Ownership as Ownership
import Effects.Occurrences as Occurrences

-- A replay obligation fixes both operands and the *observed* pair.
-- Agreement is with every implementation satisfying the Euclidean
-- specification, not just a comparison against a second quotient.
Division : ℤ → ℤ → ℤ × ℤ → Set
Division x d pair = D.Nonzero d × ((a : D.Euclidean x d) → D.observe a ≡ pair)

division : ∀ {x d pair} (valid : P.When (D.is-nonzero d)) →
           (P.compute P.quotient x d valid , P.compute P.remainder x d valid) ≡ pair →
           Division x d pair
division {x} {d} valid eq = nz , λ a → trans (D.agree a (D.divide-all x d nz)) eq
  where
  nz = D.certify (P.truth valid)

-- Two occurrences of Read at the same concrete label, with different
-- origins. The local handler sees only the direct one.
module Read where
  S : E.Signature
  S = E.signature ⊤ (λ _ → ℤ)

  open Activation.Activate S ⊤

  body : callback (ℤ × ℤ)
  body = E.ask (parameter tt , tt) λ x → E.ask (direct , tt) λ y → E.done (x , y)

  host : ℤ → ℤ → E.Host (mark ℕ)
  host outer inner (zero , tt) = outer
  host outer inner (suc _ , tt) = inner

  routed : ℤ → ℤ → ℤ × ℤ
  routed outer inner = E.answer (host outer inner) (invoke (install ambient (λ _ → 1)) body)
    where
    ambient = env (λ _ → 0) (λ _ _ → 0)

  preserves : (outer inner : ℤ) → routed outer inner ≡ (outer , inner)
  preserves outer inner = refl

  -- Selecting the first coordinate is pure. The second coordinate is a
  -- suspended field with its own layer, even when both labels coincide.
  open Projection.Layers lzero Bool using (Shape; Value; call; branch; plain)
  module Adapt = Projection.Layers.Routing lzero Bool S ⊤

  Factory : Shape
  Factory = call ⊤ (λ _ → false) λ _ →
            branch ℤ λ _ → call ⊤ (λ _ → true) (λ _ → plain ℤ)

  make : Value Factory S
  make tt = E.ask tt λ n → E.done (n , λ _ → E.request S tt)

  projected : Bool → ℤ → ℤ → ℤ × ℤ
  projected abstract-first outer inner =
    E.answer (host outer inner) (E._>>=_ (job tt) λ { (n , get) →
      E._>>=_ (get tt) λ m → E.done (n , m) })
    where
    origin : Bool → ⊤ → Source
    origin true tt = parameter tt
    origin false tt = if-first abstract-first
      where
      if-first : Bool → Source
      if-first true = parameter tt
      if-first false = direct
    job = Adapt.supply (λ _ → env (λ _ → 1) (λ _ _ → 0)) Factory
            (Adapt.store origin Factory make)

  distinct-layers : ∀ x y → projected false x y ≡ (y , x)
  distinct-layers x y = refl

  same-source : ∀ x y → projected true x y ≡ (x , x)
  same-source x y = refl

-- The source registers an outer job, two jobs before suspension and
-- another job only if the continuation resumes. The arm has its own
-- registration. Observe the actual list of request arguments.
data Mode : Set where
  immediate unused resumed : Mode

module Trace (outer first second later arm : ℕ) where
  open Ownership ℕ

  saved : Stack
  saved = second ▷ first ▷ end

  tail : Stack
  tail = outer ▷ end

  pending : Mode → Stack
  pending immediate = held saved (arm ▷ tail)
  pending unused = arm ▷ held saved tail
  pending resumed = later ▷ saved ∙ arm ▷ tail

  suffix : Mode → List ℕ
  suffix resumed = arm ∷ later ∷ []
  suffix _ = arm ∷ []

  registrations : Mode → List ℕ
  registrations m = outer ∷ first ∷ second ∷ suffix m

  -- The mode fixes the cut at the delimiter. For an explicit discard,
  -- the saved jobs start before even *registering* the arm's job.
  execution : (m : Mode) → Execution end (registrations m) (order (pending m)) end
  execution m = register outer (register first (register second
    (move (suspend {p = saved} {s = tail}) (finish m))))
    where
    finish : (k : Mode) → Execution (held saved tail)
      (suffix k) (order (pending k)) end
    finish immediate = move discard (start second (start first
      (register arm (start arm (start outer halt)))))
    finish unused = register arm (drain-executes (drain (pending unused)))
    finish resumed = register arm (move (resume {arm = arm ▷ end} {p = saved} {s = tail})
      (register later (drain-executes (drain (pending resumed)))))

  Verified : Mode → List ℕ → Set
  Verified m observed = Drain (pending m) observed × Execution end (registrations m) observed end

  verify : ∀ {m observed} → order (pending m) ≡ observed → Verified m observed
  verify {m} refl = drain (pending m) , execution m

  module Jobs = Occurrences ℕ

  correspondence : ∀ {m observed} → Verified m observed →
                   Jobs.entries (registrations m) Jobs.≅ Jobs.entries observed
  correspondence (_ , run) = Jobs.complete run

  faithful : ∀ {m observed} → Verified m observed → observed ≡ order (pending m)
  faithful (d , _) = exact d


-- Cancellation may overtake an arm holding a continuation, or the
-- resumed suffix while that arm is waiting. Both reach the same outer
-- delimiter. A second copy of the original segment would duplicate a job.
module Interrupted (outer first second later arm : ℕ) where
  open Ownership ℕ
  module Jobs = Occurrences ℕ

  body : Stack
  body = second ▷ end

  under : Stack
  under = first ▷ outer ▷ end

  cut : Bool → Stack
  cut false = arm ▷ held body (first ▷ end)
  cut true = later ▷ second ▷ arm ▷ first ▷ end

  rest : Bool → List ℕ
  rest false = []
  rest true = later ∷ []

  reached : Bool → List ℕ
  reached r = outer ∷ first ∷ second ∷ arm ∷ rest r

  finish : (r : Bool) → Execution (cut r ∙ outer ▷ end) []
                          (order (cut r) ++ outer ∷ []) end
  finish r = move (suspend {p = cut r} {s = outer ▷ end})
                 (move discard (sequence (unwind (cut r) (outer ▷ end)) (start outer halt)))

  arm-exit : (r : Bool) → Execution (arm ▷ held body under) (rest r)
                            (order (cut r) ++ outer ∷ []) end
  arm-exit false = finish false
  arm-exit true = move (resume {arm = arm ▷ end} {p = body} {s = under})
                       (register later (finish true))

  execution : (r : Bool) → Execution end (reached r) (order (cut r) ++ outer ∷ []) end
  execution r = register outer (register first (register second
    (move (suspend {p = body} {s = under}) (register arm (arm-exit r)))))

  Verified : Bool → List ℕ → Set
  Verified r observed = (order (cut r) ++ outer ∷ [] ≡ observed) ×
    (Execution end (reached r) observed end × (Jobs.entries (reached r) Jobs.≅ Jobs.entries observed))

  verify : (r : Bool) {observed : List ℕ} → order (cut r) ++ outer ∷ [] ≡ observed →
           Verified r observed
  verify r refl = refl , execution r , Jobs.complete (execution r)

  -- Also obtain the list by actually evaluating both nested handlers,
  -- independently from the stack cut above. A surviving responder
  -- conses its argument after the tail of the journal has been computed.
  open E using (∅; _⊕_; done; ask; request)
  open Q using (Block; yield; suspend; handle; defer)
  Signal = E.signature ⊤ (λ _ → ⊤)
  Journal = E.signature ℕ (λ _ → ⊤)
  O = Signal ⊕ ∅
  M = ∅ ⊕ Journal
  V = List ℕ

  prompt : Block (Signal ⊕ O) (∅ ⊕ M) V
  prompt = defer (request _ (inr (inr second))) (
    suspend (inl tt) (λ _ →
      defer (request _ (inr (inr later))) (suspend (inr (inl tt)) (λ _ → yield []) (done tt)))
      (done tt))

  decision : Bool → Q.Script O M ⊤ V
  decision true = Q.resume tt yield
  decision false = Q.prefix (suspend (inl tt) (λ _ → yield tt) (done tt)) (λ _ → Q.leave [])

  inner : Bool → Block O M V
  inner r = defer (request _ (inr first))
    (handle yield (λ _ → Q.named (Q.register (request _ (inr arm)) (decision r)))
            (λ ()) prompt)

  program : Bool → Block ∅ Journal V
  program r = defer (request _ outer)
    (handle yield (λ _ → Q.explicit (yield [])) (λ ()) (inner r))

  observe : Bool → V
  observe r = E.run (Q.finish done (λ n → done (tt , λ xs → done (n ∷ xs))) (program r))

  agrees : ∀ r → observe r ≡ order (cut r) ++ outer ∷ []
  agrees false = refl
  agrees true = refl

  from-evaluation : ∀ r {xs} → observe r ≡ xs → Verified r xs
  from-evaluation r e = verify r (trans (sym (agrees r)) e)
