{-# OPTIONS --safe --without-K #-}

-- Observe head evaluation without evaluating the argument of a call
-- first. A denied call stays suspended. Its caller can still discard
-- the result, bind it or demand it again. See Demand for the order.
open import Foundation
open import Arithmetic.Natural using (_≤_; bottom; rise; ≤-trans; ≤-refl)
open import Inference.Comparison using (maximum; lower)
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
import Evidence.Matrix as M
open import Evidence.Decision using (miss≠hit; hit-injective)

module Inference.Program.Requests {m : ℕ} (D : Language.Program (Fin m)) where

Name = Fin m
open Language Name hiding (result)
open import Inference.Program.Demand D
open import Inference.Program.Transparency D using (Bodies; _⊆_)
open import Inference.Program.Machine D using (transparent)

import Inference.Program.Script m as S
open S public hiding (required)

private
  variable
    A B P : Set
    j : Request
    u v : Head
    x y : Arg
    p : Pattern
    r : Outcome
    f : Name
    i : ℕ
    ns ks : List Event

open import Inference.Program.ClientHead m using (evaluate) public
open import Inference.Program.ClientHead m hiding (evaluate)

-- A finite observation of a terminating demand follows its actual
-- requests. The approximation can run out of credit at any point,
-- but cannot get stuck or emit a different answer.
data Follows (P : Set) {X : Set} (a : X) : Script X → List Event → Set where
  ran-out : P → Follows P a cutoff ns
  reached : Follows P a (give a) []
  selected : ∀ {s} → Follows P a s ns → Follows P a (committed i s) (inr i ∷ ns)
  asked : ∀ {k u} → Follows P a (k (body (D f))) ns → Follows P a (request f k u) (inl (f , true) ∷ ns)

private
  chain : ∀ {a : A} {b : B} {s} (k : A → Script B) g u → Follows P a s ns →
    Follows P b (k a) ks → Follows P b (handle s k g u) (ns ++ ks)
  chain k _ _ (ran-out e) _ = ran-out e
  chain k _ _ reached p = p
  chain k g u (selected h) p = selected (chain k g u h p)
  chain k g u (asked h) p = asked (chain k g u h p)

  join : ∀ {a : A} {b : B} {s} (k : A → Script B) → Follows P a s ns →
    Follows P b (k a) ks → Follows P b (s >>= k) (ns ++ ks)
  join k = chain k held waiting

  saved : ∀ {s} → Follows P v s ns → Follows P (now v) (save s) ns
  saved {ns = ns} h = subst (Follows _ _ _) (++-unit ns) (chain (give ∘ now) give waiting h reached)

  frozen : ∀ {s} l → Follows P v s ns → Follows P v (freeze l s) ns
  frozen {ns = ns} l h = subst (Follows _ _ _) (++-unit ns) (chain give held (held l) h reached)

  finish : ∀ {a : A} {b : B} {s} (k : A → Script B) → Follows P a s ns →
    Follows P b (k a) [] → Follows P b (s >>= k) ns
  finish {ns = ns} k h p = subst (Follows _ _ _) (++-unit ns) (join k h p)

  identical : ∀ k s → Follows P r s ns → Follows P r (same-kind k k s) ns
  identical item _ h = h
  identical tuple _ h = h

-- Each derivation computes one depth bound. The parameter P says
-- what would justify a cutoff. It can always be inhabited for a prefix
-- observation, and is empty once the derived bound has been met.
record Bound {X : Set} (a : X) (s : ℕ → Script X) (xs : List Event) : Set₁ where
  constructor bounded
  field
    depth : ℕ
    run-at : ∀ d {P : Set} → (suc d ≤ depth → P) → Follows P a (s d) xs

open Bound

private
  variable
    C : Set
    a : A
    b : B
    c : C
    s : ℕ → Script A
    t : ℕ → Script B
    w : ℕ → Script C
    zs : List Event

  immediate : Bound a (λ _ → give a) []
  immediate = bounded 0 λ d _ → reached

  -- All the children of a request run with the same predecessor
  -- credit. Sequence the events but take the maximum of the bounds.
  step : s 0 ≡ cutoff → Bound a (s ∘ suc) ns → Bound a s ns
  step eq h = bounded (suc (depth h)) λ where
    zero lack → subst (λ v → Follows _ _ v _) (sym eq) (ran-out (lack (rise bottom)))
    (suc n) lack → run-at h n (lack ∘ rise)

  via : Bound a s ns →
    (∀ d {P} → Follows P a (s d) ns → Follows P b (t d) ks) → Bound b t ks
  via h f = bounded (depth h) λ d lack → f d (run-at h d lack)

  pair-up : Bound a s ns → Bound b t ks →
    (∀ d {P} → Follows P a (s d) ns → Follows P b (t d) ks → Follows P c (w d) zs) →
    Bound c w zs
  pair-up h q f =
    let l , r = lower (depth h) (depth q)
    in bounded (maximum (depth h) (depth q)) λ d lack →
      f d (run-at h d (λ p → lack (≤-trans p l))) (run-at q d (λ p → lack (≤-trans p r)))

  sequenced : Bound a s ns → (k : ℕ → A → Script B) → Bound b (λ d → k d a) ks →
    Bound b (λ d → s d >>= k d) (ns ++ ks)
  sequenced h k q = pair-up h q (λ d → join (k d))

  retain : ∀ {s} → Bound v s ns → Bound (now v) (save ∘ s) ns
  retain h = via h λ _ → saved

  exclude : ∀ {i xs} → At i xs → Bound reject (λ _ → residual xs i) []
  exclude {i} {xs} e with M.present i xs
  ... | yes _ = immediate
  ... | no h = abort (h e)

  demanded-column : ∀ {p l} → ¬ (p ≡ omitted) →
    Bound r (λ d → save (evaluate d 0 (force l)) >>= test-arg d p) ns →
    Bound r (λ d → column′ (suc d) p l) ns
  demanded-column {p = p} h u with omitted? p
  ... | yes eq = abort (h eq)
  ... | no _ = u

mutual
  follows : ∀ i (h : j ⇓ v) → Bound v (λ d → evaluate d i j) (trace i h)
  follows i ready = step refl immediate
  follows {v = v} i (local {i = j} {ρ = ρ} {l = l} p h) = step refl (via (follows 0 h) same)
    where
      same : ∀ d {P} → Follows P v (evaluate d 0 (force l)) (trace 0 h) →
        Follows P v (evaluate (suc d) i (run (var j) ρ)) (trace 0 h)
      same d {P} q rewrite p = q
  follows i num = step refl immediate
  follows i bit′ = step refl immediate
  follows i unit′ = step refl immediate
  follows i empty′ = step refl immediate
  follows i record-head = step refl immediate
  follows i variant = step refl immediate
  follows i tree-head = step refl immediate
  follows i lambda = step refl immediate
  follows i acquire = step refl immediate
  follows i (beta p) = step refl (follows 0 p)
  follows i (delta p) = step refl (via (follows 0 p) λ _ → asked)
  follows i (call {ρ = ρ} {x = x} p h) =
    step refl (pair-up (follows 0 p) (follows 0 h) λ d →
      chain (λ v → evaluate d 0 (apply v (delay x ρ))) (pending-call (delay x ρ)) waiting)
  follows i (nullary h) = step refl (via (follows 0 h) λ _ → asked)
  follows i (invoke′ h) = step refl (follows 0 h)
  follows i (let′ {ρ = ρ} {t = t} p h) =
    step refl (sequenced (retain (follows 0 p)) (λ d l → evaluate d 0 (run t (l ∷ ρ))) (follows 0 h))
  follows i (match′ {x = x} {ρ = ρ} {bs = bs} p h) =
    step refl (via (sequenced (retain (follows 0 p))
      (λ d a → evaluate d 0 (select (restart a ρ bs))) (follows 0 h)) λ _ → frozen (delay (match x bs) ρ))
  follows i (row {v = v} {o = o} {ρ = ρ} {bs = bs} {gs = gs} {t = t} p h) =
    step refl (sequenced (pattern-ok p)
      (λ d z → evaluate d (next i z) (choose (retry v ρ bs) gs t ρ z)) (follows (next i o) h))
  follows i (commit h) = step refl (via (follows 0 h) λ _ → selected)
  follows i (guard {ρ = ρ} {p = p} {o = o} {r = r} {gs = gs} {t = t} q t′ h) =
    let k = λ d z → evaluate d (next i z) (choose r gs t ρ z)
    in step refl (sequenced (retain (follows 0 q)) (λ d a → test-arg d p a >>= k d)
         (sequenced (pattern-ok t′) k (follows (next i o) h)))

  pattern-ok : (h : TestsHead p v r) → Bound r (λ d → inspect d p v) (inspected h)
  pattern-ok (ascribed h) = step refl (pattern-ok h)
  pattern-ok ignore = step refl immediate
  pattern-ok capture = step refl immediate
  pattern-ok (excluded e) = step refl (exclude e)
  pattern-ok numeral = step refl immediate
  pattern-ok truth = step refl immediate
  pattern-ok empty-list = step refl immediate
  pattern-ok nonempty = step refl immediate
  pattern-ok absent = step refl immediate
  pattern-ok different = step refl immediate
  pattern-ok different′ = step refl immediate
  pattern-ok (unwrap {s = left} h) = step refl (field-ok h)
  pattern-ok (unwrap {s = right} h) = step refl (field-ok h)
  pattern-ok (short {k = k} {p = p} {q = q} {b = b} refl r h) =
    step refl (pair-up (route-ok r) (field-ok h) λ d a c →
      identical k _ (join (columns d p q) a (finish (second (column′ d q b)) c reached)))
  pattern-ok (both {k = k} {p = p} {ρ = ρ} {q = q} {b = y} refl r a b) =
    step refl (pair-up (route-ok r) (sequenced (field-ok a) (λ d → second (column′ d q y))
      (via (field-ok b) λ _ c → finish (λ z → give (extend ρ z)) c reached))
      λ d x z → identical k _ (join (columns d p q) x z))

  route-ok : ∀ {dir l h} (s : Routes dir l h x y) →
    Bound (x , y) (λ d → route d dir l h) (visited s)
  route-ok front = step refl immediate
  route-ok back = step refl immediate
  route-ok (descend {l = l} {dir = dir} h s) =
    step refl (pair-up (follows 0 h) (route-ok s) λ d p q →
      chain (descend′ d dir l) (λ _ → waiting) waiting p (finish (rebuild l) q reached))

  field-ok : (h : TestsField p x r) → Bound r (λ d → column′ d p x) (accessed h)
  field-ok skipped = step refl immediate
  field-ok (demanded {p = p} h x t) = step refl
    (demanded-column h (sequenced (retain (follows 0 x)) (λ d → test-arg d p) (pattern-ok t)))

-- A client and a full evaluator demand exactly the same sequence
-- until the first denied body, inclusive. With no denial this is the
-- entire log. After a denial the residual may still be consumed.
data Agrees (δ : Bodies) : List Event → Log → Set where
  done′ : Agrees δ [] []
  row′ : ∀ {xs} → Agrees δ ns xs → Agrees δ (inr i ∷ ns) (inr i ∷ xs)
  allowed : ∀ {xs t} → δ f ≡ hit t → Agrees δ ns xs →
    Agrees δ (inl (f , true) ∷ ns) (inl (f , true) ∷ xs)
  refused : ∀ {xs} → δ f ≡ miss → Agrees δ (inl (f , true) ∷ ns) (inl (f , false) ∷ xs)

correct : ∀ δ → δ ⊆ transparent → ∀ {a : A} {t log u} →
  Follows P a t ns → read δ t ≡ hit (log , u) → Agrees δ ns log
correct δ h (ran-out _) ()
correct δ h reached refl = done′
correct δ h (selected {s = s} w) p with read δ s in q | p
... | miss | ()
... | hit (xs , _) | refl = row′ (correct δ h w q)
correct δ h (asked {f = f} {k = k} {u = u} w) p with δ f in e
... | hit t with hit-injective (h f e)
...   | refl with read δ (k t) in q | p
...     | miss | ()
...     | hit (xs , _) | refl = allowed e (correct δ h w q)
correct δ h (asked {f = f} {u = u} w) p | miss with read δ u | p
... | miss | ()
... | hit (xs , _) | refl = refused e

-- Only the definitions consulted by this execution must be visible.
Available : Bodies → Log → Set
Available δ log = ∀ {f} → At (inl (f , true)) log → δ f ≡ transparent f

complete-log : ∀ {δ log} → Agrees δ ns log → Available δ ns → log ≡ ns
complete-log done′ _ = refl
complete-log (row′ h) ok = cong (_ ∷_) (complete-log h (ok ∘ there))
complete-log (allowed e h) ok = cong (_ ∷_) (complete-log h (ok ∘ there))
complete-log (refused p) ok = abort (miss≠hit (trans (sym p) (ok here)))

private
  after : Log → Log
  after [] = []
  after (_ ∷ xs) = xs

  necessary : ∀ {δ log} → δ ⊆ transparent → Agrees δ ns log → ns ≡ log → Available δ ns
  necessary g (row′ q) eq (there i) = necessary g q (cong after eq) i
  necessary g (allowed p q) eq here = trans p (sym (g _ p))
  necessary g (allowed p q) eq (there i) = necessary g q (cong after eq) i
  necessary g (refused _) ()

private
  head-order : (h : j ⇓ v) → Bound v (λ d → at-head d j) (trace 0 h)
  head-order h = via (follows 0 h) λ d p →
    subst (Follows _ _ _) (++-unit (trace 0 h)) (chain give (probe-fallback d) waiting p reached)

  exact : ∀ δ {a : A} {s} → Follows ⊥ a s ns → Available δ ns → read δ s ≡ hit (ns , answer a)
  exact δ (ran-out ())
  exact δ reached ok = refl
  exact δ (selected p) ok rewrite exact δ p (ok ∘ there) = refl
  exact δ (asked p) ok rewrite ok here | exact δ p (ok ∘ there) = refl

  smaller : ∀ {n} → ¬ (suc n ≤ n)
  smaller {suc n} (rise h) = smaller h

-- Specialize the order theorem to the two machines on a common
-- caller. Simulation supplies the head derivation for any completed
-- execution. A caller may demand only the outer constructor.
import Inference.Program.ClientSound as ClientSound
import Inference.Program.Transparency as Transparency
private module T = Transparency D
import Inference.Program.Progress D as Progress
import Inference.Program.Simulation D as Sim
import Inference.Program.Machine as Machine
private module Mch = Machine D
import Inference.Program.Substitution D as Sub
open import Inference.Program.Continuation D using (Finishes; module Identity)

module Client (δ : Bodies) (genuine : δ ⊆ transparent) where
  private module Semantics = ClientSound D δ genuine
  private module Strict = Progress.Client (T.access δ genuine)

  observed : ℕ → Env → Term → Choice (Report Head)
  observed = observe δ

  -- The recorded answers, including refusals after earlier refusals,
  -- are the exact requirements of an observation. Unrequested names
  -- may change freely. Any larger allowance preserves the whole reply.
  module Recorded {n ρ t} {a : Report Head} (ok : observed n ρ t ≡ hit a) where
    private
      root = run t (fst (Sim.inputs ρ))
      at-credit = λ ε k → read ε (at-head k root)

    replay : ∀ ε {k} → n ≤ k → SameOn δ ε (fst a) → at-credit ε k ≡ hit a
    replay ε h = stable (longer h root) ok

    necessary-answers : ∀ ε → ε ⊆ transparent → ∀ {k u} →
      at-credit ε k ≡ hit (fst a , u) → SameOn δ ε (fst a)
    necessary-answers ε h {k} = S.required genuine h (at-head n root) (at-head k root) ok

    increase : ∀ {k} → n ≤ k → observed k ρ t ≡ hit a
    increase h = replay δ h (λ _ → refl)

    -- Evaluate *after* a substitution. The original open computation
    -- need not have a strict run. Reuse exactly its recorded reply.
    after-input : ∀ σ {ξ w} → Sub.env σ ρ ≡ ξ →
      Mch._↝_ (Mch._▷_ (Mch.run t ξ) []) (Mch._▷_ (Mch.return w) []) →
      Semantics.Saved σ w (snd a)
    after-input σ e path = Semantics.after-input σ n ρ t e path ok

    -- A single observation can be interpreted twice. The assignments
    -- need not agree on the arguments or on the representation of a
    -- closure. Both interpretations inherit exactly the result relation.
    paired : ∀ σ τ {ξ η} → Sub.env σ ρ ≡ ξ → Sub.env τ ρ ≡ η →
      ∀ {R} → Progress.Preserved R (Mch._▷_ (Mch.run t ξ) []) (Mch._▷_ (Mch.run t η) []) →
      Σ Value λ v → Σ Value λ w →
        Semantics.Saved σ v (snd a) × Semantics.Saved τ w (snd a) × R v w
    paired σ τ h k p = let open Progress.Preserved p in
      lhs , rhs , after-input σ h run-l , after-input τ k run-r , related

  demands : ∀ n ρ t {log u} → observed n ρ t ≡ hit (log , u) →
    ∀ {v} (d : run t (fst (Sim.inputs ρ)) ⇓ v) → Agrees δ (trace 0 d) log
  demands n ρ t e d = correct δ genuine (run-at (head-order d) n {⊤} (λ _ → tt)) e

  -- The bound follows the demand derivation. It says nothing about
  -- the compiler's fixed cutoff or requests of an untaken alternative.
  module Completed {ρ t} (h : run t (fst (Sim.inputs ρ)) ⇓ v) where
    cost = depth (head-order h)
    log = trace 0 h

    needs : ∀ n {u} → observed n ρ t ≡ hit (log , u) → Available δ log
    needs n p = necessary genuine (demands n ρ t p h) refl

    sufficient : Available δ log → ∀ n → cost ≤ n → observed n ρ t ≡ hit (log , answer v)
    sufficient ok n size = exact δ
      (run-at (head-order h) n (λ p → smaller (≤-trans p size))) ok

  -- Each log comes from the very term being checked. The typing
  -- derivation supplies its run, even for a failed conversion.
  record Explanation (n : ℕ) (ρ : Env) (t : Term) (report : Report Head) : Set where
    constructor explained
    recorded = fst report
    field
      observation : observed n ρ t ≡ hit report
      execution : Finishes (Mch._▷_ (Mch.run t ρ) [])
      result : Head
      demand : run t (fst (Sim.inputs ρ)) ⇓ result
      represents : Sim.Represents (fst execution) result
      agrees : Agrees δ (trace 0 demand) recorded
    open Completed {ρ = ρ} demand public
    open Recorded {n} {ρ} {t} observation public

    -- This also holds when the recorded trace contains denials.
    meaning : Semantics.Saved neutral (fst execution) (snd report)
    meaning = after-input neutral (Identity.same ρ) (snd execution)

    -- Agreement with an accessible full trace includes its semantic
    -- head, even if the original allowance was below our upper bound.
    obtained : Available δ log → report ≡ (log , answer result)
    obtained h = let l , r = lower n cost in
      hit-injective (trans (sym (increase l)) (sufficient h (maximum n cost) r))

    -- The strict machine and the head evaluator may request different
    -- bodies. Use the same underlying run without equating their stops.
    module Evaluation = Strict.Cut (Strict.cut (snd execution))

    matches : Available δ log → recorded ≡ log
    matches = complete-log agrees

    required : recorded ≡ log → Available δ log
    required eq = necessary genuine agrees (sym eq)

  observes-run : ∀ n ρ t {log u} → observed n ρ t ≡ hit (log , u) →
    Finishes (Mch._▷_ (Mch.run t ρ) []) → Explanation n ρ t (log , u)
  observes-run n ρ t e p =
    let w , d , r = Sim.simulate (snd p) (snd (Sim.inputs ρ))
    in explained e p w d r (demands n ρ t e d)

-- A probe prints only observations. A comparison uses the same
-- suspended-head search as a branch conversion. In particular the
-- comparison does not need to inspect an unused opaque argument.
import Inference.Opacity
import Inference.Program.Facts D as F
import Inference.Program.Congruence D as C
open import Evidence.Decision using (Witness; extract)
open import Data.Decision using (accepts; position?)

module Probe (boundary : T.Access) (ρ : Env) (l r z : Term) where
  open T.Access boundary using (lookup; genuine)
  module Calls = Client lookup genuine

  private
    start : Term → Mch.State
    start t = Mch._▷_ (Mch.run t ρ) []

    collect-log : (p : Choice (Report Head)) → Choice (Σ (Report Head) λ xs → p ≡ hit xs)
    collect-log miss = miss
    collect-log (hit xs) = hit (xs , refl)

  module Capture (n : ℕ) where
    Record : Term → Set
    Record t = Σ (Report Head) λ xs → Calls.observed n ρ t ≡ hit xs

    sample : Choice (Record l × Record r × Record z)
    sample =
      then-match (collect-log (Calls.observed n ρ l)) λ a →
      then-match (collect-log (Calls.observed n ρ r)) λ b →
      then-match (collect-log (Calls.observed n ρ z)) λ c →
      hit (a , b , c)

  open Snapshot public

  Summary = (Log × Shape) × (Log × Shape) × (Log × Shape)

  report : ∀ n → Witness (Capture.sample n) → Summary
  report n h = let a , b , c = extract (Capture.sample n) h
    in summarize (fst a) , summarize (fst b) , summarize (fst c)

  -- A trace ending at the expansion limit cannot prove either
  -- conversion or non-conversion. Keep it outside Dec. The replay
  -- checks the observed path by the same fresh-binder comparison
  -- used by Suspension.Build, with its own head evaluation allowance.
  data Verdict : Set where
    decided : Bool → Verdict
    cutoff-at : C.BodyTrace → Verdict

  private
    pair : ℕ → ℕ → Term → Term → Choice Verdict
    pair n d a b with C.Search.search boundary n d (start a) (start b)
    ... | C.exhausted path = hit (cutoff-at path)
    ... | _ = then-match (F.Compare.examine boundary [] n (start a) (start a) (start b) position? n)
      λ h → hit (decided (accepts (fst h)))

  verdicts : ℕ → ℕ → Choice Verdict × Choice Verdict × Choice Verdict
  verdicts n d = pair n d l r , pair n d l z , pair n d r z

  private
    replies : Summary → Bodies → List (Choice Term) × List (Choice Term) × List (Choice Term)
    replies (a , b , c) δ = answers δ (fst a) , answers δ (fst b) , answers δ (fst c)

    same-log : Bodies → ℕ → Term → Log → Set
    same-log δ k t xs = Σ (Reply Head) λ u → observe δ k ρ t ≡ hit (xs , u)

  SameAnswers : Summary → Bodies → Set
  SameAnswers view ε = replies view lookup ≡ replies view ε

  SameLogs : Summary → Bodies → ℕ → Set
  SameLogs (a , b , c) ε k =
    same-log ε k l (fst a) × same-log ε k r (fst b) × same-log ε k z (fst c)

  module Replay (n : ℕ) (ok : Witness (Capture.sample n)) where
    private
      records = extract (Capture.sample n) ok
    module Lhs = Calls.Recorded {n} {ρ} {l} (snd (fst records))
    module Rhs = Calls.Recorded {n} {ρ} {r} (snd (fst (snd records)))
    module Operand = Calls.Recorded {n} {ρ} {z} (snd (snd (snd records)))

    -- Equal printed heads can hide different captures or arguments.
    -- Preserve the complete reply up to lookup of saved variables.
    private
      left-report = fst (fst records)
      right-report = fst (fst (snd records))
      witness-report = fst (snd (snd records))

    saved-replies = snd left-report , snd right-report , snd witness-report

    private
      result-of : Report Head → Reply Head
      result-of = unaliased ∘ snd

    Shared = (result-of left-report ≡ result-of witness-report) ×
      (result-of right-report ≡ result-of witness-report)

    -- Full replies preserve suspended arguments and environments.
    -- SameLogs deliberately forgets all three results and head shapes.
    Repeats : Bodies → ℕ → Set
    Repeats ε k = (observe ε k ρ l ≡ hit left-report) × (observe ε k ρ r ≡ hit right-report) ×
      (observe ε k ρ z ≡ hit witness-report)

    -- Public code can change the order of lookups, or even perform
    -- more of them. Ignore these logs. A suspended variable can be
    -- replaced by its binding, but other suspensions must still agree.
    private
      answers-with : Bodies → ℕ → Term → Reply Head → Set
      answers-with ε k t v = Σ (Report Head) λ a →
        (observe ε k ρ t ≡ hit a) × (result-of a ≡ v)

    Retains : Bodies → ℕ → Set
    Retains ε k = answers-with ε k l (result-of left-report) ×
      answers-with ε k r (result-of right-report) × answers-with ε k z (result-of witness-report)

    module Checked {view : Summary} (printed : report n ok ≡ view) where
      AgreesOn = SameAnswers view
      Logs = SameLogs view

      consulted-bodies : ∀ {ε} → AgreesOn ε →
        SameOn lookup ε (fst left-report) × SameOn lookup ε (fst right-report) ×
        SameOn lookup ε (fst witness-report)
      consulted-bodies {ε} h =
        let e = subst (λ v → SameAnswers v ε) (sym printed) h
        in consulted (fst left-report) (cong fst e) ,
           consulted (fst right-report) (cong (fst ∘ snd) e) ,
           consulted (fst witness-report) (cong (snd ∘ snd) e)

      logs : ∀ {ε k} → Repeats ε k → Logs ε k
      logs {ε} {k} (a , b , c) = subst (λ v → SameLogs v ε k) printed
        ((snd left-report , a) , (snd right-report , b) , (snd witness-report , c))

      -- Agreement suffices even for another implementation. Recovering
      -- body identity from a log requires a common declaration table.
      replay : ∀ {ε k} → n ≤ k → AgreesOn ε → Repeats ε k
      replay {ε} h same =
        let a , b , c = consulted-bodies {ε} same
        in Lhs.replay ε h a , Rhs.replay ε h b , Operand.replay ε h c

      from-answers : ∀ {ε} → AgreesOn ε → Retains ε n
      from-answers {ε} eq =
        let a , b , c = replay {ε} (≤-refl n) eq
        in (left-report , a , refl) , (right-report , b , refl) , (witness-report , c , refl)

      recorded : Retains lookup n
      recorded = from-answers {lookup} refl

      requires : ∀ {ε k} → ε ⊆ transparent → Logs ε k → AgreesOn ε
      requires {ε} {k} genuine′ same =
        let (_ , a) , (_ , b) , (_ , c) = subst (λ v → SameLogs v ε k) (sym printed) same
            x = same-answers (fst left-report) (Lhs.necessary-answers ε genuine′ {k} a)
            y = same-answers (fst right-report) (Rhs.necessary-answers ε genuine′ {k} b)
            w = same-answers (fst witness-report) (Operand.necessary-answers ε genuine′ {k} c)
        in subst (λ v → SameAnswers v ε) printed (cong₂ _,_ x (cong₂ _,_ y w))

-- Every request, including any past a denial, is stable under
-- changes to all other bodies. Use the very same policy as conversions.
module Hidden (p : Inference.Opacity.Policy) (client : ℕ) (E : Program)
    (same : ∀ f → T.Client.Allowed p client f → body (D f) ≡ body (E f)) where
  open T.Client p client using (visible; module Replace)
  module Proof = Replace E same

  preserves : (s : Script A) → read (visible D) s ≡ read (visible E) s
  preserves = unchanged _ _ Proof.forward Proof.backward

  observation : ∀ n ρ t → observe (visible D) n ρ t ≡ observe (visible E) n ρ t
  observation n ρ t = preserves (at-head n (run t (from-env ρ)))
