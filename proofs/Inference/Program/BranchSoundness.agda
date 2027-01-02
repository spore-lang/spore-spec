{-# OPTIONS --safe --without-K #-}

-- Typing is parametric in every child response. Specializing it to
-- recursive answers is a separate well-founded argument.
module Inference.Program.BranchSoundness where

open import Foundation
open import Arithmetic.Natural using (_<_; rise)
open import Evidence.Decision using (Choice; hit; miss; nat?)
open import Inference.Program.Branch
open import Inference.Program.BranchRun
open import Inference.Program.Operands
import Inference.Program.OperandSoundness as O
import Inference.Program.OperandSubstitution as Sub
import Inference.Program.BranchCheck as Check
import Inference.Program.BranchSharing as Sharing
import Data.Enumeration as E

data Answer {ℓ k} {X : Set ℓ} (m : Mode) (P : X → Set k) : Choice X → Set (ℓ ⊔ k) where
  none : m ≡ optional → Answer m P miss
  some : ∀ {x} → P x → Answer m P (hit x)

private
  variable
    ℓ k : Level
    A L : Set
    X : Set ℓ
  data Aligned {ℓ k} {U : Set} {X : Set ℓ} (P : U → X → Set k) : List U → List X → Set (ℓ ⊔ k) where
    nil : Aligned P [] []
    cons : ∀ {τ y ds ys} → P τ y → Aligned P ds ys → Aligned P (τ ∷ ds) (y ∷ ys)

  module _ {U : Set} {P : U → X → Set k} where
    snoc : ∀ {ds ys τ y} → Aligned P ds ys → P τ y → Aligned P (ds ++ (τ ∷ [])) (ys ++ (y ∷ []))
    snoc nil q = cons q nil
    snoc (cons h hs) q = cons h (snoc hs q)

    entry : ∀ {ds ys} t z → Aligned P ds ys → ∀ j → j < length ds → P (get t ds j) (get z ys j)
    entry t z nil _ ()
    entry t z (cons h _) zero _ = h
    entry t z (cons _ hs) (suc j) (rise b) = entry t z hs j b

    earlier : ∀ {ds ys} z → Aligned P ds ys → ∀ j → j < length ds → ∀ later →
      get z (ys ++ later) j ≡ get z ys j
    earlier z nil _ ()
    earlier z (cons _ _) zero b later = refl
    earlier z (cons _ hs) (suc j) (rise b) later = earlier z hs j b later

    last : ∀ {ds ys} (z : X) → Aligned P ds ys → ∀ x more → get z (ys ++ (x ∷ more)) (length ds) ≡ x
    last z nil x more = refl
    last z (cons _ h) x more = last z h x more

-- Relate the lexical positions used for conversion to actual returned
-- answers. Let-bound expressions have no recursive provenance.
module Origins {ℓ} {X : Set ℓ} (d : X) (m : Mode) (root : Code A)
    (answer : Sharing.Paths.Occurrence m root → Choice X) where
  open Sharing.Meaning m root answer public

  private
    Holds : Slot → Choice X → Set ℓ
    Holds miss y = y ≡ y
    Holds (hit i) y = y ≡ answer i

    direct-at : Slot → X → Set ℓ
    direct-at p x = Holds p (hit x)

    direct-entry : ∀ {xs ys} → Aligned direct-at xs ys → ∀ i →
      Holds (get miss xs i) (hit (get d ys i))
    direct-entry nil _ = refl
    direct-entry (cons h _) zero = h
    direct-entry (cons _ zs) (suc i) = direct-entry zs i

    sum-entry : ∀ {xs os} → Aligned Holds xs os → ∀ i →
      Holds (get miss xs i) (get miss os i)
    sum-entry nil _ = refl
    sum-entry (cons h _) zero = h
    sum-entry (cons _ zs) (suc i) = sum-entry zs i

    equal : ∀ {p q y z} → Holds p y → Holds q z → SameAnswer (p , q) → y ≡ z
    equal {miss} _ _ (_ , ())
    equal {hit _} {miss} _ _ (_ , ())
    equal {hit _} {hit _} h k eq = trans h (trans eq (sym k))

  Earlier : Mode → List Slot → State X → Set ℓ
  Earlier direct xs ρ = Aligned direct-at xs (fst ρ)
  Earlier optional xs ρ = Aligned Holds xs (snd ρ)

  empty′ : ∀ mode → Earlier mode [] empty
  empty′ direct = nil
  empty′ optional = nil

  let-at : ∀ mode {xs ρ} → Earlier mode xs ρ → ∀ v → Earlier mode (advance mode xs) (bind ρ v)
  let-at direct h v = snoc h refl
  let-at optional h v = h

  at-subject : ∀ {xs ρ} (i j : ℕ) tail → Earlier optional xs ρ → Satisfies (opening i j xs tail) →
    (get miss (snd ρ) i ≡ get miss (snd ρ) j) × Satisfies tail
  at-subject i j tail h agrees with nat? i j
  ... | yes refl = refl , agrees
  ... | no _ = equal (sum-entry h i) (sum-entry h j) (agrees here) , λ k → agrees (there k)

  at-call : ∀ mode (p : Binding) {xs ρ} i tail → Earlier mode xs ρ →
    Satisfies (demand mode p xs (hit i) tail) →
    ((∀ j → p ≡ repeated j → (mode ≡ direct) × (hit (get d (fst ρ) j) ≡ answer i)) × Satisfies tail)
  at-call _ (own _) _ _ _ q = (λ _ ()) , q
  at-call direct (repeated j) i tail h q =
    (λ { .j refl → refl , equal {q = hit i} (direct-entry h j) refl (q here) }) , λ k → q (there k)
  at-call optional (repeated j) _ _ _ q = abort (snd (q here))

  arrival : ∀ mode {xs ρ y} → (i : Occurrence) → Earlier mode xs ρ → y ≡ answer i →
    (y ≡ miss → mode ≡ optional) → Earlier mode (xs ++ (hit i ∷ [])) (keep mode ρ y)
  arrival direct {y = hit _} _ h eq _ = snoc h eq
  arrival direct {y = miss} _ _ _ bad with bad refl
  ... | ()
  arrival optional _ h eq _ = snoc h eq

module For {ℓ k} {X : Set ℓ} (d : X) (P : ℕ → List X → X → Set k) (s : Signature) (m : Mode) where
  module C = Check s m
  module T = O.AtIndex d P s
  module R = Run d s m
  private
    n = count s
    variable
      γ : C.Scope
      ρ : State X

  Valid : Frame X → Set (ℓ ⊔ k)
  Valid (xs , f , α) = T.Input α xs f

  Delivers : Frame X → Choice X → Set (ℓ ⊔ k)
  Delivers a = Answer m (P n (R.target a))

  -- These obligations are independent. Each handler must work at
  -- every correctly specialized input, even on an unselected row.
  Children : ∀ {b : Code A} → Handlers L X b → Set (ℓ ⊔ k)
  Children {b = b} h = ∀ {ts c} (i : Site ts c b) a → Valid a → Delivers a (fst (h i a))

  module Input {xs : List X} {f : Algebra X} {α : Indices X} (p : T.Input α xs f) where
    private
      a = xs , f , α
      module V = Eval d f
      module H = T.Step p
      payload = λ ps → T.AtFamily α n (V.values xs ps)
      read = λ vs → V.term (locals d xs vs)

    -- Aliases remain equal to their computed values under *any*
    -- later extension of the payload slots. In particular a late
    -- caller cannot capture an earlier local definition.
    record Active (γ : C.Scope) (ρ : State X) : Set (ℓ ⊔ k) where
      constructor active
      open C.Scope γ
      field
        vs : List X
        bound : ∀ more → Aligned (H.Local (vs ++ more)) targets vs
        stored : Aligned (Answer m ∘ payload) sums (snd ρ)
        names : ∀ more → map (read (vs ++ more)) aliases ≡ fst ρ
        -- A remembered association survives arbitrary later payloads
        -- and arbitrary later requests, independently.
        recalled : ∀ j i → opened j ≡ hit i → ∀ more later →
          get miss (snd ρ ++ later) j ≡ hit (get d (vs ++ more) i)

      current : Aligned (H.Local vs) targets vs
      current = subst (λ us → Aligned (H.Local us) targets vs) (++-unit vs) (bound [])

      module BodyAt = H.Receiving targets vs (entry (0 , []) d current)
      module I = Sub.Instantiate d f xs vs
      actual : ∀ t → read vs (expand aliases t) ≡ read (fst ρ) t
      actual t = trans (I.expanded aliases t) (cong (λ us → read us t)
        (trans (cong (λ us → map (read us) aliases) (sym (++-unit vs))) (names [])))

      -- Keep this derivation even when a later instruction ignores t.
      local : ∀ {t j qs} → C.HasType γ t j qs →
        T.AtFamily α j (V.terms (locals d xs vs) qs) (read (fst ρ) t)
      local {t} {j} {qs} h = subst (T.AtFamily α j (V.terms (locals d xs vs) qs)) (actual t) (BodyAt.sound h)

    module Here {γ : C.Scope} {ρ : State X} (z : Active γ ρ) where
      open C.Scope γ
      open Active z
      define-at : ∀ t → Active (C.bind γ t) (bind ρ (read (fst ρ) t))
      define-at t = active vs bound stored stable recalled
        where
        stable : ∀ more → map (read (vs ++ more)) (aliases ++ (expand aliases t ∷ [])) ≡
          fst ρ ++ (read (fst ρ) t ∷ [])
        stable more =
          let eq = trans (Sub.Instantiate.expanded d f xs (vs ++ more) aliases t)
                     (cong (λ us → read us t) (names more))
          in trans (Sub.spine-map (read (vs ++ more)) aliases (expand aliases t ∷ []))
            (cong₂ _++_ (names more) (cong (_∷ []) eq))

      fresh : ∀ {τ x} → (∀ more → H.Local (vs ++ more) τ x) → Active (C.extend γ τ) (bind ρ x)
      fresh {τ} {x} h = active (vs ++ (x ∷ [])) extended stored stable prior
        where
        extended : ∀ more → Aligned (H.Local ((vs ++ (x ∷ [])) ++ more))
          (targets ++ (τ ∷ [])) (vs ++ (x ∷ []))
        extended more rewrite ++-assoc vs (x ∷ []) more =
          snoc (bound (x ∷ more)) (h (x ∷ more))

        prior : ∀ j i → opened j ≡ hit i → ∀ more later →
          get miss (snd ρ ++ later) j ≡ hit (get d ((vs ++ (x ∷ [])) ++ more) i)
        prior j i eq more later rewrite ++-assoc vs (x ∷ []) more = recalled j i eq (x ∷ more) later
        stable : ∀ more → map (read ((vs ++ (x ∷ [])) ++ more)) (aliases ++ (saved (length targets) ∷ [])) ≡
          fst ρ ++ (x ∷ [])
        stable more rewrite ++-assoc vs (x ∷ []) more =
          trans (Sub.spine-map (read (vs ++ (x ∷ more))) aliases (saved (length targets) ∷ []))
            (cong₂ _++_ (names (x ∷ more)) (cong (_∷ []) (last d current x more)))

      introduce : ∀ {ps x} → payload ps x → Active (C.payload γ ps) (bind ρ x)
      introduce {ps} {x} h = fresh {τ = n , weaken ps} (λ more →
        subst (λ ts → T.AtFamily α n ts x) (sym (Sub.Instantiate.opened d f xs (vs ++ more) ps)) h)

      Extension : C.Scope → State X → Set (ℓ ⊔ k)
      Extension δ σ = Σ (Active δ σ) λ w →
        ∀ i → i < length targets → get d (Active.vs w) i ≡ get d vs i

      reopen : ∀ j {x} → j < length sums → get miss (snd ρ) j ≡ hit x →
        payload (get [] sums j) x → Extension (C.row γ j true) (bind ρ x)
      reopen j {x} valid same h with opened j in eq
      ... | hit i = active vs bound stored stable recalled , λ _ _ → refl
        where
        injective : ∀ {u v : X} → hit u ≡ hit v → u ≡ v
        injective refl = refl
        stable : ∀ more → map (read (vs ++ more)) (aliases ++ (saved i ∷ [])) ≡ fst ρ ++ (x ∷ [])
        stable more = trans (Sub.spine-map (read (vs ++ more)) aliases (saved i ∷ []))
          (cong₂ _++_ (names more) (cong (_∷ []) (injective (trans (sym (recalled j i eq more []))
            (trans (earlier miss stored j valid []) same)))))
      ... | miss = active (vs ++ (x ∷ [])) (Active.bound (introduce h)) stored (Active.names (introduce h)) now ,
        (λ i b → earlier d current i b (x ∷ []))
        where
        now : ∀ k i → C.remember opened j (length targets) k ≡ hit i → ∀ more later →
          get miss (snd ρ ++ later) k ≡ hit (get d ((vs ++ (x ∷ [])) ++ more) i)
        now k i t more later with nat? k j
        ... | no _ = Active.recalled (introduce h) k i t more later
        ... | yes refl with t
        ...   | refl rewrite ++-assoc vs (x ∷ []) more =
                trans (earlier miss stored k valid later) (trans same (sym (cong hit (last d current x more))))

      -- After choosing a row, discard exactly its fresh binders.
      -- A type expressed using only the old slots is preserved under
      -- both this restriction and every subsequent extension.
      resume-match : ∀ {δ σ} {τ : SlotType} {t} → C.ClosedAt (length targets) (snd τ) →
        Extension δ σ → C.Target δ t τ → Active (C.extend γ τ) (bind ρ (read (fst σ) t))
      resume-match {σ = σ} {τ = i , ps} {t} closed (w , older) typed = fresh {τ = i , ps}
        (λ more → subst (λ us → T.AtFamily α i us (read (fst σ) t)) (spine-eq more ps closed)
          (Active.local w {t = t} typed))
        where
        mutual
          stable : ∀ more u → C.Visible (length targets) u → read (Active.vs w) u ≡ read (vs ++ more) u
          stable more absent _ = refl
          stable more (arg _) _ = refl
          stable more (saved j) h = trans (older j h) (sym (earlier d current j h more))
          stable more (use j ts) h = cong (f j) (spine-eq more ts h)

          spine-eq : ∀ more ts → C.ClosedAt (length targets) ts →
            V.terms (locals d xs (Active.vs w)) ts ≡ V.terms (locals d xs (vs ++ more)) ts
          spine-eq more [] _ = refl
          spine-eq more (u ∷ us) (h , rest) = cong₂ _∷_ (stable more u h) (spine-eq more us rest)

      match-at : ∀ j tag l r τ → j < length sums → C.ClosedAt (length targets) (snd τ) →
        C.Target (C.row γ j tag) l τ → C.Target (C.row γ j (C.flip tag)) r τ →
        Active (C.extend γ τ) (bind ρ (R.matched a ρ tag (get miss (snd ρ) j) l r))
      match-at j tag l r τ valid closed left right
        with get miss (snd ρ) j in eq | entry [] miss stored j valid | tag
      ... | hit x | some hx | true = resume-match {τ = τ} {t = l} closed (reopen j valid eq hx) left
      ... | hit x | some hx | false = resume-match {τ = τ} {t = r} closed (reopen j valid eq hx) right
      ... | miss | none _ | true = resume-match {τ = τ} {t = r} closed (z , λ _ _ → refl) right
      ... | miss | none _ | false = resume-match {τ = τ} {t = l} closed (z , λ _ _ → refl) left

      keep-at : ∀ m′ {ps y} → m′ ≡ m → Answer m′ (payload ps) y →
        Active (C.receive m′ γ ps) (keep m′ ρ y)
      keep-at direct _ (none ())
      keep-at direct _ (some h) = introduce h
      keep-at optional {ps} {y} eq h = active vs bound
        (snoc stored (subst (λ m′ → Answer m′ (payload ps) y) eq h)) names
        λ j i e more later → trans (cong (λ os → get miss os j) (++-assoc (snd ρ) (y ∷ []) later))
          (recalled j i e more (y ∷ later))

      receive : ∀ q {ps y} → Answer m (payload ps) y →
        (∀ j → q ≡ repeated j → (m ≡ direct) × (hit (get d (fst ρ) j) ≡ y)) →
        Active (C.receive-at q γ ps) (keep m ρ y)
      receive (own _) h _ = keep-at m refl h
      receive (repeated i) {y = y} _ link =
        let eq , same = link i refl
            step = trans (cong (keep m ρ) (sym same)) (cong (λ r → keep r ρ (hit (get d (fst ρ) i))) eq)
        in subst (Active (C.bind γ (saved i))) (sym step) (define-at (saved i))

    start : Active C.initial empty
    start = active [] (λ _ → nil) nil (λ _ → refl) (λ j i ())


    module Block {A L} (root : Code A) (h : Handlers L X root) where
      open Origins d m root (λ { (_ , c , i) → fst (h i (R.advance a c)) }) public

      HereAt : ∀ {b : Code A} → Into b → Handlers L X b
      HereAt f i = h (f i)

      private
        sum : ∀ {σ qs} → m ≡ optional → Earlier m qs σ → Earlier optional qs σ
        sum {σ} {qs} e = subst (λ mode → Earlier mode qs σ) e

        more : ∀ {σ τ qs} → m ≡ optional → Earlier m qs σ → snd σ ≡ snd τ → Earlier m qs τ
        more {σ} {τ} {qs} e r eq =
          subst (λ mode → Earlier mode qs τ) (sym e)
            (subst (λ os → Earlier optional qs (fst τ , os)) eq (sum {σ} {qs} e r))

        only : ∀ {y} {Q : X → Set k} → Answer m Q y → y ≡ miss → m ≡ optional
        only (none eq) _ = eq
        only (some _) ()

      sound : ∀ {qs} (b : Code A) (u : Into b) → C.Checked γ b → Active γ ρ →
        Earlier m qs ρ → Satisfies (needs b u qs) → Children h →
        Delivers a (fst (R.run b (HereAt {b} u) a ρ))
      sound (give t) _ ok z _ _ _ =
        some (subst (P n (T.Input.motive p)) (Active.actual z t) (Active.BodyAt.apply-body z ok))
      sound nothing _ ok z _ _ _ = none ok
      sound (give-sum j) _ (_ , valid , eq) z _ _ _ =
        subst (λ qs → Answer m (payload qs) _) eq (entry [] miss (Active.stored z) j valid)
      sound {γ = γ} {ρ} {qs} (bind-from i j tag l r b) u
          (o , valid , (left , _ , closed) , (right , _) , eq , tail) z old links kids
        with at-subject {qs} {ρ} i j (needs b (λ k → u (joined k)) qs) (sum {ρ} {qs} o old) links
      ... | same , rest rewrite same =
        sound {qs = qs} b (λ k → u (joined k)) tail
          (Here.match-at z j tag l r (C.inferred (C.row γ j tag) l) valid closed left
            (subst (C.Target (C.row γ j (C.flip tag)) r) (sym eq) right))
          (more {ρ} {bind ρ _} {qs} o old refl) rest kids
      sound {ρ = ρ} {qs} (define t b) u (_ , ok) z old links kids =
        sound {qs = advance m qs} b (λ i → u (after i)) ok (Here.define-at z t)
          (let-at m {qs} {ρ} old _) links kids
      sound {ρ = ρ} {qs} (request style′ ts c b) u (ok , _ , tail) z old links kids =
        let y = fst (h (u this) (R.advance a c))
            i = ts , c , u this
            later = qs ++ (hit i ∷ [])
            typed = kids (u this) (R.advance a c) (H.accepts ok)
            same = subst (λ us → Answer m (P n us) y) (H.specializes ok) typed
            need , rest = at-call m style′ {qs} {ρ} i (needs b (λ k → u (next k)) later) old links
        in sound {qs = later} b (λ k → u (next k)) tail (Here.receive z style′ same need)
            (arrival m {qs} {ρ} {y} i old refl (only same)) rest kids
      sound {ρ = ρ} {qs} (inspect-from i j tag l r) u (o , valid , left , right) z old links kids
        with at-subject {qs} {ρ} i j
          (needs l (λ k → u (first k)) qs ++ needs r (λ k → u (second k)) qs)
          (sum {ρ} {qs} o old) links
      ... | same , rest rewrite same
        with get miss (snd ρ) j in eq | entry [] miss (Active.stored z) j valid | tag
      ... | hit x | some hx | true =
        sound {qs = qs} l (λ k → u (first k)) left (fst (Here.reopen z j valid eq hx))
          (more {ρ} {bind ρ x} {qs} o old refl) (λ k → rest (E.prefix k)) kids
      ... | hit x | some hx | false =
        sound {qs = qs} r (λ k → u (second k)) right (fst (Here.reopen z j valid eq hx))
          (more {ρ} {bind ρ x} {qs} o old refl) (λ k → rest (E.suffix (needs l (λ j → u (first j)) qs) k)) kids
      ... | miss | none _ | true =
        sound {qs = qs} r (λ k → u (second k)) right z old
          (λ k → rest (E.suffix (needs l (λ j → u (first j)) qs) k)) kids
      ... | miss | none _ | false =
        sound {qs = qs} l (λ k → u (first k)) left z old (λ k → rest (E.prefix k)) kids

      closed : C.Checked C.initial root → Satisfies obligations → Children h →
        Delivers a (fst (R.run root h a empty))
      closed ok eq = sound {qs = []} root (λ i → i) ok start (empty′ m) eq
