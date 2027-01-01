{-# OPTIONS --safe --without-K #-}

-- A fibre can be any many-sorted algebra. Membership in Bⱼ is
-- indexed by the full list of preceding values. In particular the
-- answer need not be a set with decidable equality.
module Inference.Program.OperandSoundness where

open import Foundation
open import Arithmetic.Natural using (_<_; rise)
open import Evidence.Decision using (hit)
open import Inference.Program.Operands
open import Inference.Program.OperandSubstitution using (module Instantiate)
open import Inference.Program.Transfers using (arity-of; module Header; module Reindex; module Replace; module Site)

private
  variable
    ℓ : Level
    X : Set ℓ

  size : ∀ n (ρ : ℕ → X) → length (prefix n ρ) ≡ n
  size zero ρ = refl
  size (suc n) ρ = cong suc (size n (ρ ∘ suc))

  last-index : ∀ (fs : List X) x → at (fs ++ (x ∷ [])) (length fs) ≡ hit x
  last-index [] x = refl
  last-index (_ ∷ fs) x = last-index fs x

module AtIndex {ℓ k} {X : Set ℓ} (d : X) (R : ℕ → List X → X → Set k) where
  private
    variable
      j : ℕ
      fs : List Operation
      t : Expr
      ps ts : List Expr
      x : X
      ys xs : List X
      f : Algebra X

      α : Indices X
      m : Families

  -- α interprets each local family in the original telescope. An
  -- entire sequence of reindexings is represented by composition.
  AtFamily : Indices X → ℕ → List X → X → Set k
  AtFamily α j ps x = R j (α j ps) x

  data Values (α : Indices X) (ys : List X) : List X → Set (ℓ ⊔ k) where
    empty : Values α ys []
    extend : AtFamily α (length ys) ys x → Values α (ys ++ (x ∷ [])) xs → Values α ys (x ∷ xs)

  private
    lookup : Values α ys xs → ∀ j → j < length xs →
      let p = ys ++ prefix j (get d xs) in AtFamily α (length p) p (get d xs j)
    lookup empty _ ()
    lookup {ys = ys} (extend h _) zero _ rewrite ++-unit ys = h
    lookup {α} {ys} (extend {x} {xs} _ p) (suc j) (rise b) =
      subst (λ z → AtFamily α (length z) z (get d xs j)) (++-assoc ys (x ∷ []) (prefix j (get d xs))) (lookup p j b)

    entry : Values α [] xs → ∀ j → j < length xs →
      AtFamily α j (prefix j (get d xs)) (get d xs j)
    entry {α} {xs} p j b = subst (λ i → AtFamily α i (prefix j (get d xs)) (get d xs j))
      (size j (get d xs)) (lookup p j b)

  -- Require the function at all valid arguments, including those
  -- that never occur in a test run.
  Valid : Indices X → List Operation → Algebra X → Set (ℓ ⊔ k)
  Valid α fs f = ∀ {g} j → at fs j ≡ hit g → ∀ xs → length xs ≡ arity g → Values α [] xs →
    AtFamily α (family g) (Eval.values d f xs (indices g)) (f j xs)

  module Interpret {α : Indices X} {fs : List Operation} {f : Algebra X} (valid : Valid α fs f)
      (base : Families) {xs old : List X}
      (args : Values (α ∙ Eval.image d f base (get d old)) [] xs) (held : Values α [] old) where
    private
      module V = Eval d f
      module S = Instantiate d f xs old
      ρ = locals d xs old
      Γ = context base (length xs) (length old)
      applies : ∀ ts → length (V.terms ρ ts) ≡ length ts
      applies [] = refl
      applies (t ∷ ts) = cong suc (applies ts)

      more : ∀ ps t → V.terms ρ (ps ++ (t ∷ [])) ≡ V.terms ρ ps ++ (V.term ρ t ∷ [])
      more [] t = refl
      more (p ∷ ps) t = cong (V.term ρ p ∷_) (more ps t)

      vars : ∀ i σ → V.terms ρ (prefix i σ) ≡ prefix i (V.term ρ ∘ σ)
      vars zero σ = refl
      vars (suc i) σ = cong (V.term ρ (σ 0) ∷_) (vars i (σ ∘ suc))

      field-at : ∀ a j → j < limit Γ a → AtFamily α j (V.terms ρ (domain Γ a j)) (ρ a j)
      field-at parameter j p rewrite S.abstracted base j (variables j) | vars j (slot parameter) = entry args j p
      field-at outer j p rewrite vars j (slot outer) = entry held j p

    mutual
      sound : Derives fs Γ t j ps → AtFamily α j (V.terms ρ ps) (V.term ρ t)
      sound (variable′ {j} {a} p) = field-at a j p
      sound (invoke {j} {f = g} {ts} e l p) =
        subst (λ ys → AtFamily α (family g) ys (f j (V.terms ρ ts))) (sym (S.application ts (indices g)))
          (valid j e (V.terms ρ ts) (trans (applies ts) l) (spine-sound p))

      spine-sound : SpineAt fs Γ m ps ts → Values (α ∙ V.reindex m xs) (V.terms ρ ps) (V.terms ρ ts)
      spine-sound done = empty
      spine-sound {m} (next {t} {ps} h p) =
        extend (subst (λ i → AtFamily (α ∙ V.reindex m xs) i (V.terms ρ ps) (V.term ρ t)) (sym (applies ps))
          (subst (λ zs → AtFamily α (length ps) zs (V.term ρ t)) (S.supplied-type m (length ps) ps) (sound h)))
          (subst (λ ys → Values (α ∙ V.reindex m xs) ys _) (more ps t) (spine-sound p))

    length-ok = applies

  module AtSignature (s : Signature) where
    private
      fs′ = operations s
      n = count s

    record Input (α : Indices X) (xs : List X) (f : Algebra X) : Set (ℓ ⊔ k) where
      constructor supply′
      field
        arity-ok : length xs ≡ n
        fields : Values α [] xs
        operations-ok : Valid α fs′ f

      motive = α n (Eval.values d f xs (result s))
      call = f (callback s) xs

      direct : R n motive call
      direct = operations-ok (callback s) (last-index (helpers s) (op n n (result s))) xs arity-ok fields

    -- Transforming the indices is valid for every well-typed prefix
    -- at every family, even those not demanded by the final result.
    Reindexes : Indices X → Indices X → Set (ℓ ⊔ k)
    Reindexes α β = ∀ j → j < suc n → ∀ ys → length ys ≡ arity-of s j →
      Values (α ∙ β) [] ys → (length (β j ys) ≡ arity-of s j) × Values α [] (β j ys)

    unit : ∀ {α} → Reindexes α unchanged
    unit j b ys l p = l , p

    compose-maps : ∀ {α β γ} → Reindexes α β → Reindexes (α ∙ β) γ → Reindexes α (β ∙ γ)
    compose-maps {γ = γ} p q j b ys l h = let k , v = q j b ys l h in p j b (γ j ys) k v

    open Input
    module Step {α : Indices X} {xs : List X} {f : Algebra X} (p : Input α xs f) where
      private
        module V = Eval d f
        module I = Interpret {α} {fs′} {f} (operations-ok p) retain (fields p) empty

        previous : ∀ b → Values α [] (project b xs [])
        previous inherit = empty
        previous constant = fields p

        size-held : ∀ b → length (project b xs []) ≡ project b n 0
        size-held inherit = refl
        size-held constant = arity-ok p

      -- Interpret the syntax derivation directly. This route does not
      -- evaluate a call trace or use the eventual result equality.
      instantiate : ∀ {t j ps} → Has fs′ n t j ps →
        AtFamily α j (V.values xs ps) (V.value xs t)
      instantiate {t} {j} {ps} h =
        I.sound (subst (λ i → Has fs′ i t j ps) (sym (arity-ok p)) h)

      next-map : Families → Indices X
      next-map u = α ∙ V.reindex u xs

      private
        operation : ∀ {bs u} → Replace.Aligned n fs′ bs u fs′ bs →
          Valid (next-map u) fs′ (V.replace (V.held u xs) bs)
        operation {bs} {u} ok {g} j e ys l args =
          subst (λ z → AtFamily α (family g) z (V.replace (V.held u xs) bs j ys))
            (B.bound u (family g) (indices g)) (body (Replace.lookup n fs′ bs u ok j e))
          where
          old = project (leading u) xs []
          module B = Instantiate.Using d f ys old bs
          module T = Replace n fs′ bs u
          agrees : ∀ b → V.term (locals d ys old) (T.applied g b) ≡ V.apply (V.held u xs) b ys
          agrees (ref i) = cong (f i) (Instantiate.actuals d f ys old l)
          agrees (lambda _) = refl

          body : ∀ {b} → T.Implements g b →
            AtFamily α (family g) (V.terms (locals d ys old) (T.required g)) (V.apply (V.held u xs) b ys)
          body {b} (_ , q) =
            subst (AtFamily α (family g) (V.terms (locals d ys old) (T.required g))) (agrees b)
              (Interpret.sound {α} {fs′} {f} (operations-ok p) u args (previous (leading u))
                (subst (λ Γ → Derives fs′ Γ (T.applied g b) (family g) (T.required g))
                  (sym (cong₂ (context u) l (size-held (leading u)))) q))

        each-family : ∀ u → Reindex.Formed s u → Reindexes α (V.reindex u xs)
        each-family retain _ = unit
        each-family u@(redirect a rows) ok j b ys l p′ =
          let len , typed = Reindex.lookup s {a} {rows} ok j b
              module J = Interpret {α} {fs′} {f} (operations-ok p) u p′ (previous a)
              args = subst (λ Γ → SpineAt fs′ Γ retain [] (row rows j))
                (sym (cong₂ (context u) l (size-held a))) typed
          in trans (J.length-ok _) len , J.spine-sound args

      reindexes : ∀ {c} → Site.Checked s c → Reindexes α (V.reindex (families c) xs)
      reindexes Site.same-call = unit
      reindexes (Site.changed {m = m} ok _ _ _ _) = each-family m ok

      -- Build the next input and prove equality of the two motives
      -- in the original telescope, using the same checked call.
      accepts : ∀ {c} → Site.Checked s c → let ys , g = V.advance c xs in Input (next-map (families c)) ys g
      accepts Site.same-call = p
      accepts (Site.changed {ts} {bs} {m} _ l h hs _) = supply′ (trans (I.length-ok ts) l)
        (I.spine-sound (subst (λ i → SpineAt fs′ (plain i) m [] ts) (sym (arity-ok p)) h))
        (operation hs)

      converts : ∀ {c} (h : Site.Checked s c) → motive (accepts h) ≡ motive p
      converts Site.same-call = refl
      converts (Site.changed {ts} {bs} {m} _ _ _ _ eq) =
        cong (α n) (trans (sym (Instantiate.Using.Result.specialized d f xs [] bs m n ts (result s)))
          (cong (V.values xs) eq))

-- Use the syntax itself as the fibre. This turns the relational
-- theorem into an ordinary source typing derivation at free variables.
module Free (s : Signature) where
  open import Arithmetic.Natural using (_≤_; ≤-refl; ≤-trans; ≤-step)
  private
    fs = operations s
    n = count s
  Member : ℕ → List Expr → Expr → Set
  Member i ps t = Has fs n t i ps
  module Syntax = AtIndex absent Member
  open Syntax using (Values; empty; extend)
  module F = Syntax.AtSignature s

  private
    as-spine : ∀ {ps xs} → Values unchanged ps xs → Spine fs n ps xs
    as-spine empty = done
    as-spine (extend h hs) = next h (as-spine hs)

    snoc : ∀ {ps xs t} → Values unchanged ps xs → Member (length (ps ++ xs)) (ps ++ xs) t →
      Values unchanged ps (xs ++ (t ∷ []))
    snoc empty h = extend (subst (λ ys → Member (length ys) ys _) (++-unit _) h) empty
    snoc {ps} (extend {x} {xs} h hs) p = extend h
      (snoc hs (subst (λ ys → Member (length ys) ys _) (sym (++-assoc ps (x ∷ []) xs)) p))

    last : ∀ j (ρ : ℕ → Expr) → prefix j ρ ++ (ρ j ∷ []) ≡ prefix (suc j) ρ
    last zero ρ = refl
    last (suc j) ρ = cong (ρ 0 ∷_) (last j (ρ ∘ suc))

    fields : ∀ j → j ≤ n → Values unchanged [] (variables j)
    fields zero _ = empty
    fields (suc j) p = subst (Values unchanged []) (last j (slot parameter))
      (snoc (fields j (≤-trans (≤-step (≤-refl j)) p))
        (subst (λ i → Member i (variables j) (arg j)) (sym (size j (slot parameter))) (variable′ p)))

    identity : Syntax.Valid unchanged fs use
    identity j e xs l h = invoke e l (as-spine h)

  initial : F.Input unchanged (variables n) use
  initial = F.supply′ (size n (slot parameter)) (fields n (≤-refl n)) identity

  private
    first : ∀ {i j} → i < j → ∀ ρ → get absent (prefix j ρ) i ≡ ρ i
    first {zero} {suc j} _ ρ = refl
    first {suc i} {suc j} (rise p) ρ = first p (ρ ∘ suc)

    mutual
      fixed : ∀ {gs t i ps} → Has gs n t i ps → Symbolic.value (variables n) t ≡ t
      fixed (variable′ {a = parameter} p) = first p (slot parameter)
      fixed (variable′ {a = outer} ())
      fixed (invoke {j} _ _ hs) = cong (use j) (fixed-args hs)

      fixed-args : ∀ {gs ps ts} → Spine gs n ps ts → Symbolic.values (variables n) ts ≡ ts
      fixed-args done = refl
      fixed-args (next h p) = cong₂ _∷_ (fixed h) (fixed-args p)

  declared : Header.Formed s → F.Input.motive initial ≡ result s
  declared h = fixed-args (Header.Formed.motive h)
