{-# OPTIONS --safe --without-K #-}

-- Evaluate the suffix along the *same* sequence of source labels
-- as the data machine. The witness fixes the order, multiplicity and
-- final site. There is no extra recursion allowance or sample bound.
open import Foundation
open import Arithmetic.Natural using (bottom; rise)
open import Data.Decision using (All; prepend)
import Inference.Program.Transfers as Checks
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax using (module Language; hit)
open import Inference.Program.Operands hiding (goal)
import Inference.Program.Operands as O
import Inference.Program.OperandSubstitution as Sub
import Inference.Program.OperandSoundness as Sound
import Inference.Program.Returns as Returns
import Inference.Program.CallTrace as History
import Inference.Program.BranchLinear as Linear
import Inference.Program.Replay as R

module Inference.Program.Invocation {m : ℕ} (D : Language.Program (Fin m)) (q : R.Query m)
    {plan : Returns.Shape (Fin m) (R.Query.witness q)} (s : Signature)
    (typed : Returns.Suffix.Typed (Fin m) s plan) where

open Language (Fin m) using (Term; Value; Env)
import Inference.Program.Substitution D as S
open History D q plan hiding (module Later)
open Returns (Fin m) using (Label; change; module Suffix)
open Suffix.Typed typed
open Typing s

private
  variable
    ℓ k : Level
    X : Set ℓ
    term : Term
    v : Value
    ρ : Env
    es : List Entry
    e′ : Entry
    label : Label
    actions : List Label

sites : List Entry → List Label
sites = map Entry.source

-- Discharge every local premise using the labels of the actual
-- execution. Looking up a position does not compare labels: the same
-- source branch may have been visited many times.
Ready : List Label → Set
Ready = All (λ a → Checks.Site.Checked s (change (fst (snd a))))

written : Chain term v ρ es → Ready (sites es)
written (finish h _) = prepend (transfers (Visit.written h)) λ ()
written (advance h _ _ _ tail) = prepend (transfers (Visit.written h)) (written tail)

position : At e′ es → At (Entry.source e′) (sites es)
position here = here
position (there i) = there (position i)

rest : At label actions → List Label
rest {actions = us} here = us
rest (there i) = rest i

remaining : Ready actions → (i : At label actions) → Ready (rest i)
remaining h here = h
remaining h (there i) = remaining (λ k → h (there k)) i

before : At label actions → List Label
before here = []
before (there {y = a} i) = a ∷ before i

Frame : ∀ {ℓ} → Set ℓ → Set ℓ
Frame = Fibre

Tail : List Label → Set
Tail = All (λ a → pending (change (fst (snd a))) ≡ forward)

module Run {ℓ} {X : Set ℓ} (d : X) where
  goal : Frame X → List X
  goal = O.goal d s

  start : List Label → List X → Algebra X → Frame X
  start [] xs f = xs , f , unchanged
  start (a ∷ as) xs f =
    let c = change (fst (snd a))
        ys , g = Eval.advance d f c xs
        zs , k′ , α = start as ys g
    in zs , k′ , (Eval.reindex d f (families c) xs ∙ α)

  -- One fold evaluates a whole invocation or plugs the answer of
  -- a residual invocation into the suspended prefix. In either case
  -- a continuation runs with the original caller, not the callee.
  fold : List Label → List X → Algebra X → (List X → Algebra X → X) → X
  fold [] xs f end = end xs f
  fold (a ∷ as) xs f end =
    let c = change (fst (snd a))
        ys , g = Eval.advance d f c xs
    in Eval.unwind d f (pending c) xs (fold as ys g end)

  answer : List Label → List X → Algebra X → X
  answer as xs f = fold as xs f (λ ys g → g (callback s) ys)

  plug : List Label → List X → Algebra X → X → X
  plug as xs f y = fold as xs f (λ _ _ → y)

  -- If every preceding call forwards its result, the suspended
  -- context acts as the identity for every child value.
  bypass : ∀ as → Tail as → ∀ xs f y → plug as xs f y ≡ y
  bypass [] _ xs f y = refl
  bypass (a ∷ as) h xs f y rewrite h here =
    let ys , g = Eval.advance d f (change (fst (snd a))) xs
    in bypass as (λ j → h (there j)) ys g y

  current : At label actions → List X → Algebra X → Frame X
  current i = start (before i)

  resumes : ∀ (i : At label actions) xs f → let ys , g , _ = current i xs f in
    plug (before i) xs f (answer (rest i) ys g) ≡ answer actions xs f
  resumes here xs f = refl
  resumes (there {y = a} i) xs f =
    let c = change (fst (snd a))
        ys , g = Eval.advance d f c xs
    in cong (Eval.unwind d f (pending c) xs) (resumes i ys g)

  module Typed {k} (P : ℕ → List X → X → Set k) where
    open Sound.AtIndex d P s public

    Initial = Input unchanged

    reached : ∀ {α xs f} (p : Input α xs f) → Ready actions → (i : At label actions) →
      let ys , g , β = current i xs f in Σ (Input (α ∙ β) ys g) λ q′ →
        (∀ {y} → P (count s) (Input.motive q′) y →
          P (count s) (Input.motive p) (plug (before i) xs f y)) ×
        (Tail (before i) → Input.motive q′ ≡ Input.motive p) × Reindexes α β
    reached p _ here = p , (λ h → h) , (λ _ → refl) , unit
    reached p h (there i) =
      let ok = h here
          q′ , use-result , eq , maps = reached (Step.accepts p (fst ok)) (λ j → h (there j)) i
          same = λ (h′ : Tail (_ ∷ before i)) → trans (eq (λ j → h′ (there j))) (Step.converts p ok (h′ here))
      in q′ , (λ r → Step.restore p ok (use-result r)) , same , compose-maps (Step.reindexes p (fst ok)) maps

    preserves : ∀ {α xs f} (input : Input α xs f) → Ready actions →
      P (count s) (Input.motive input) (answer actions xs f)
    preserves {actions = []} p _ = Input.direct p
    preserves {actions = a ∷ as} p h =
      Step.restore p (h here) (preserves {actions = as} (Step.accepts p (fst (h here))) (λ j → h (there j)))

-- Rebinding data slots keeps the selected source actions. The
-- simultaneous field and function substitution can be non-injective.
module Later {ℓ k} {X : Set ℓ} (d : X) {Y : Set k} (e : Y) (r : X → Y) (base : r d ≡ e) where
  private module Map = Sub.Map {d = d} {e = e} r base

  -- Compare all fields and every replacement function at a chosen
  -- occurrence, even if the same recursive branch was selected before.
  open Map public using (Related)
  goal-law = Map.goal-law s

  prefix-law : ∀ as xs {ys f g} → map r xs ≡ ys → Map.Preserves f g →
    Related (Run.start d as xs f) (Run.start e as ys g)
  prefix-law [] xs p h = p , h , λ j ts → refl
  prefix-law (a ∷ as) xs {f = f} {g} refl h =
    let u = change (fst (snd a))
        ys , f′ = Eval.advance d f u xs
        zs , g′ = Eval.advance e g u (map r xs)
        p , q′ = Map.Along.advance {f = f} {g = g} h u xs
        _ , _ , α = Run.start d as ys f′
        p′ , h′ , on-tail = prefix-law as ys {zs} {f′} {g′} p q′
        move = Map.Along.reindex {f = f} {g = g} h (families u) xs
        target = Eval.reindex e g (families u) (map r xs)
    in p′ , h′ , λ j ts → trans (move j (α j ts)) (cong (target j) (on-tail j ts))

  module Rebound (σ : ℕ → Value) where
    private
      module H = History.Later D q plan σ
      locate : (i : At e′ es) → Σ (At (H.change e′) (map H.change es)) λ j → before (position i) ≡ before (position j)
      locate here = here , refl
      locate (there {y = y} i) = let j , eq = locate i in there j , cong (Entry.source y ∷_) eq

    at-step : ∀ {term′ w fs} → Chain term v ρ es → Chain term′ w (S.env σ ρ) fs →
      (i : At e′ es) → ∀ xs {ys f g} → map r xs ≡ ys → Map.Preserves f g →
      Σ (At (H.change e′) fs) λ j → (before (position i) ≡ before (position j)) ×
        Related (Run.current d (position i) xs f) (Run.current e (position j) ys g)
    at-step p q′ i xs {ys} {f} {g} eq h rewrite H.same-calls p q′ =
      let j , same = locate i
      in j , same , subst (λ as → Related (Run.current d (position i) xs f) (Run.start e as ys g))
        same (prefix-law (before (position i)) xs {ys} {f} {g} eq h)

  private
    folded : ∀ as xs {ys f g} → map r xs ≡ ys → Map.Preserves f g →
      ∀ k₁ k₂ → (∀ zs {u w} → Map.Preserves u w → r (k₁ zs u) ≡ k₂ (map r zs) w) →
      r (Run.fold d as xs f k₁) ≡ Run.fold e as ys g k₂
    folded [] xs {f = f} {g} refl h k₁ k₂ end = end xs {f} {g} h
    folded (a ∷ as) xs {f = f} {g} refl h k₁ k₂ end =
      let c = change (fst (snd a))
          ys , f′ = Eval.advance d f c xs
          zs , g′ = Eval.advance e g c (map r xs)
          p , h′ = Map.Along.advance {f = f} {g = g} h c xs
      in trans (Map.Along.unwind {f = f} {g = g} h (pending c) xs (Run.fold d as ys f′ k₁))
        (cong (Eval.unwind e g (pending c) (map r xs)) (folded as ys {zs} {f′} {g′} p h′ k₁ k₂ end))

  natural : ∀ as xs {f g} → Map.Preserves f g →
    r (Run.answer d as xs f) ≡ Run.answer e as (map r xs) g
  natural as xs {f} {g} h = folded as xs {map r xs} {f} {g} refl h
    (λ ys u → u (callback s) ys) (λ ys w → w (callback s) ys) (λ ys p → p (callback s) ys)

  plug-law : ∀ as xs {f g} → Map.Preserves f g → ∀ y →
    r (Run.plug d as xs f y) ≡ Run.plug e as (map r xs) g (r y)
  plug-law as xs {f} {g} h y = folded as xs {map r xs} {f} {g} refl h
    (λ _ _ → y) (λ _ _ → r y) (λ _ _ → refl)

  commutes : ∀ σ {term′ w fs} → Chain term v ρ es →
    Chain term′ w (S.env σ ρ) fs → ∀ xs {f g} → Map.Preserves f g →
    r (Run.answer d (sites es) xs f) ≡ Run.answer e (sites fs) (map r xs) g
  commutes {es = es} σ p q′ xs {f} {g} h rewrite History.Later.same-sites D q plan σ p q′ =
    natural (sites es) xs {f} {g} h

module Free = Sound.Free s

expression : List Label → Expr
expression as = Run.answer absent as (variables (count s)) use

source : Ready actions → Has (operations s) (count s) (expression actions) (count s) (result s)
source {actions} h = subst (λ ps → Has (operations s) (count s) (expression actions) (count s) ps)
  (Free.declared formed) (Run.Typed.preserves absent Free.Member Free.initial h)

private
  module Substitute {ℓ} {X : Set ℓ} (d : X) (xs : List X) (f : Algebra X) where
    module I = Sub.Instantiate d f xs []
    evaluate = Eval.value d f xs
    module N = Later absent d evaluate refl

    specialize : length xs ≡ count s → ∀ as →
      evaluate (expression as) ≡ Run.answer d as xs f
    specialize l as = trans (N.natural as (variables (count s)) {use} {f} I.interprets)
      (cong (λ ys → Run.answer d as ys f) (I.supplied l))

    -- The saved slots may be left empty or extended by the
    -- specialized result of the recursive invocation.
    plug : ∀ old → length xs ≡ count s → ∀ as t →
      let read = Eval.term d f (locals d xs old) in
      read (Run.plug absent as (variables (count s)) use t) ≡ Run.plug d as xs f (read t)
    plug old l as t =
      let module V = Sub.Instantiate d f xs old
          read = Eval.term d f (locals d xs old)
          module L = Later absent d read refl
      in trans (L.plug-law as (variables (count s)) {use} {f} V.interprets t)
        (cong (λ ys → Run.plug d as ys f (read t)) (V.supplied l))

-- Substituting into the synthesized source term computes exactly
-- what threading the live values and functions through the calls does.
-- A concrete client can share a small list of source actions by
-- proving it is the projection of this chain. The client cannot
-- choose a shorter execution or add an arbitrary amount of fuel.
module Recorded {term : Term} {v : Value} {ρ : Env} {es : List Entry}
    (chain : Chain term v ρ es) (as : List Label) (exact : sites es ≡ as) where
  private
    h : Ready as
    h = subst Ready exact (written chain)
  actual = expression as
  derivation = source h

  -- Every recursive position of this actual chain can also be read
  -- as a block. Its inputs come from the recorded source occurrence.
  module AsBlock {event : Label} {ts c} (i : At event as)
      (site : fst (snd event) ≡ Returns.recur ts c) where
    module B = Linear s
    checked : B.C.Checked B.C.initial (B.block ts c)
    checked = B.checked ts c (subst B.S.Checked (cong change site) (h i))

    module AtCaller {ℓ} {X : Set ℓ} (d : X) (xs : List X) (f : Algebra X) where
      private
        frame = Run.current d i xs f
        module Step = B.Execute d (fst frame) (fst (snd frame)) (snd (snd frame))
      same-return = Step.resumes {L = Label} ts c

  -- Reify the pending prefix itself as an open source expression.
  -- Slot zero is the one as-yet unknown result. It can occur many
  -- times in the body and cannot occur in its own declared type.
  module ContextAt {event : Label} (i : At event as) where
    private
      n = count s
      xs = variables n
      module OpenRun = Run absent
      module T = OpenRun.Typed Free.Member
      current = OpenRun.current i xs use
      plug = OpenRun.plug (before i) xs use

    expected = OpenRun.goal current
    body = plug (saved 0)

    private
      module Fill (bs : List Expr) where
        module Rename = Sub.Read absent use (both (slot parameter) (get absent bs))
        module L = Later absent absent (expand bs) refl

        fixed : ∀ j u → map (expand bs) (prefix j (slot parameter ∘ u)) ≡ prefix j (slot parameter ∘ u)
        fixed zero u = refl
        fixed (suc j) u = cong (arg (u 0) ∷_) (fixed j (u ∘ suc))

        initial : map (expand bs) xs ≡ xs
        initial = fixed n (λ j → j)

        stable : map (expand bs) expected ≡ expected
        stable = L.goal-law current current (L.prefix-law (before i) xs {xs} {use} {use} initial Rename.interprets)

        fills : expand bs body ≡ plug (get absent bs 0)
        fills = trans (L.plug-law (before i) xs {use} {use} Rename.interprets (saved 0))
          (cong (λ ys → OpenRun.plug (before i) ys use (get absent bs 0)) initial)

      module A = Free.Await expected
      module B = OpenRun.Typed A.Member
      fresh : A.Member n expected (saved 0)
      fresh = subst (λ ps → A.Member n ps (saved 0))
        (trans (Fill.Rename.as-map [] expected) (Fill.stable [])) (variable′ (rise bottom))

    body-typed : Derives (operations s) (waiting n expected) body n (result s)
    body-typed = subst (λ ps → A.Member n ps body) (Free.declared formed)
      (fst (snd (B.reached A.initial h i)) fresh)

    -- Plug in *any* term of the child's specialized type. Then
    -- specialize to the residual computation of this very execution.
    insert : ∀ {t} → Free.Member n expected t → Free.Member n (result s) (expand (t ∷ []) body)
    insert {t} p = subst (Free.Member n (result s)) (sym (Fill.fills (t ∷ [])))
      (subst (λ ps → Free.Member n ps (plug t)) (Free.declared formed)
        (fst (snd (T.reached Free.initial h i)) p))

    child = OpenRun.answer (rest i) (fst current) (fst (snd current))
    child-typed : Free.Member n expected child
    child-typed = T.preserves (fst (T.reached Free.initial h i)) (remaining h i)

    recovers : expand (child ∷ []) body ≡ actual
    recovers = trans (Fill.fills (child ∷ [])) (OpenRun.resumes i xs use)

  -- Report the proper subcalls, including a child whose value the
  -- enclosing computation discards. Index by invocation, not by label.
  private
    Response = List Expr × Expr

    below : (bs : List Label) → (∀ {a} → At a bs → Response) → List Response
    below [] f = []
    below (_ ∷ []) f = []
    below (_ ∷ b ∷ bs) f = f (there here) ∷ below (b ∷ bs) (λ j → f (there j))

    select : ∀ {bs j} (i : At label bs) (f : ∀ {a} → At a bs → Response) →
      length (before i) ≡ suc j → at (below bs f) j ≡ hit (f i)
    select here f ()
    select (there here) f refl = refl
    select (there (there i)) f refl = select (there i) (λ k → f (there k)) refl

    response : ∀ {event} → At event as → Response
    response i = ContextAt.expected i , ContextAt.child i

  children = below as response

  child-at : ∀ {event j} (i : At event as) → length (before i) ≡ suc j →
    at children j ≡ hit (ContextAt.expected i , ContextAt.child i)
  child-at i = select i response

  module With {ℓ k} {X : Set ℓ} (d : X) (P : ℕ → List X → X → Set k)
      {xs : List X} {f : Algebra X} (p : Run.Typed.Initial d P xs f) where
    private
      open Substitute d xs f
      module T = Run.Typed d P
    inferred = T.Input.motive p
    value = Run.answer d as xs f
    -- Two independent typings. The first substitutes into the open
    -- source derivation. The second follows the successive calls.
    from-source : P (count s) inferred (evaluate actual)
    from-source = T.Step.instantiate p derivation

    preserves : P (count s) inferred value
    preserves = T.preserves p h

    computes : evaluate actual ≡ value
    computes = specialize (T.Input.arity-ok p) as

    module AtStep {event : Label} (i : At event as) where
      fields = fst (Run.current d i xs f)
      operations-at = fst (snd (Run.current d i xs f))
      reindexed = snd (snd (Run.current d i xs f))
      symbolic = Run.current absent i (variables (count s)) use
      instantiated : N.Related symbolic (fields , operations-at , reindexed)
      instantiated = N.prefix-law (before i) (variables (count s)) {xs} {use} {f}
        (I.supplied (T.Input.arity-ok p)) I.interprets
      private evidence = T.reached p h i

      -- The current result may have a different motive. Its symbolic
      -- indices are instantiated with exactly the same substitution.
      at-motive : map evaluate (Run.goal absent symbolic) ≡ T.Input.motive (fst evidence)
      at-motive = N.goal-law symbolic (fields , operations-at , reindexed) instantiated
      checked = fst evidence
      resume-here = Run.plug d (before i) xs f
      -- Independent of which child value will eventually be produced.
      restore-here : ∀ {y} → P (count s) (T.Input.motive checked) y →
        P (count s) inferred (resume-here y)
      restore-here = fst (snd evidence)

      resume-term = Run.plug absent (before i) (variables (count s)) use

      -- An open answer can be inserted before or after instantiating
      -- the enclosing fields and operations, even if they identify slots.
      resume-substitution : ∀ t → evaluate (resume-term t) ≡ resume-here (evaluate t)
      resume-substitution = plug [] (T.Input.arity-ok p) (before i)

      private module C = ContextAt i
      read-body : X → X
      read-body y = Eval.term d f (locals d xs (y ∷ [])) C.body

      -- Substitute directly into the open typing of the suspended
      -- expression. This does not use the proof by unwinding.
      body-preserves : ∀ {y} → P (count s) (T.Input.motive checked) y → P (count s) inferred (read-body y)
      body-preserves {y} hy =
        let module Back = T.Step.Returning p C.expected {y}
              (subst (λ vs → P (count s) vs y) (sym (trans (I.as-map C.expected) at-motive)) hy)
            open-at = Derives (operations s) (waiting (count s) C.expected) C.body (count s)
        in Back.apply-body (subst open-at (sym (Free.weakened formed)) C.body-typed)

      body-computes : ∀ y → read-body y ≡ resume-here y
      body-computes y = plug (y ∷ []) (T.Input.arity-ok p) (before i) (saved 0)

      same-motive : Tail (before i) → T.Input.motive checked ≡ inferred
      same-motive = fst (snd (snd evidence))
      domains : T.Reindexes unchanged reindexed
      domains = snd (snd (snd evidence))
      same-result : resume-here (Run.answer d (rest i) fields operations-at) ≡ value
      same-result = Run.resumes d i xs f

      -- The residual source has the current target. Only the pending
      -- caller computations turn it back into the original target.
      residual = expression (rest i)
      residual-typed = source (remaining h i)
      private module Here = Substitute d fields operations-at
      at-child : P (count s) (T.Input.motive checked) (Here.evaluate residual)
      at-child = T.Step.instantiate checked residual-typed

      from-here : P (count s) inferred (resume-here (Here.evaluate residual))
      from-here = restore-here at-child

      same-source : resume-here (Here.evaluate residual) ≡ evaluate actual
      same-source = trans (cong resume-here (Here.specialize (T.Input.arity-ok checked) (rest i)))
        (trans same-result (sym computes))

module Applied {term : Term} {v : Value} {ρ : Env} {es : List Entry} (h : Chain term v ρ es) where
  module Along = Recorded h
  open Along (sites es) refl public

  -- The very same chain fixes the ordered source paths and all
  -- caller arguments. Neither can be recovered from the result alone.
  visits = map (λ e → fst (Entry.source e) , Entry.caller e) es
