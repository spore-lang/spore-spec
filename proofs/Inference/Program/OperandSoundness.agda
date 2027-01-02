{-# OPTIONS --safe --without-K #-}

-- A fibre can be any many-sorted algebra. Membership in Bⱼ is
-- indexed by the full list of preceding values. In particular the
-- answer need not be a set with decidable equality.
module Inference.Program.OperandSoundness where

open import Foundation
open import Arithmetic.Natural using (_<_; rise)
open import Evidence.Decision using (hit)
open import Inference.Program.Operands
open import Inference.Program.OperandSubstitution using (module Instantiate; spine-map)
open import Inference.Program.Transfers using (module Header; module Reindex; module Replace; module Site; module Post)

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

module AtIndex {ℓ k} {X : Set ℓ} (d : X) (R : ℕ → List X → X → Set k) (s : Signature) where
  open Typing s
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

  data Chain (ds : Domains) (α : Indices X) (ys : List X) : List X → Set (ℓ ⊔ k) where
    empty : Chain ds α ys []
    extend : AtFamily α (requested ds (length ys)) (inputs s (requested ds (length ys)) ys) x →
      Chain ds α (ys ++ (x ∷ [])) xs → Chain ds α ys (x ∷ xs)

  Values = Chain sequential

  private
    lookup : ∀ {ds} → Chain ds α ys xs → ∀ j → j < length xs →
      let p = ys ++ prefix j (get d xs)
          i = requested ds (length p)
      in AtFamily α i (inputs s i p) (get d xs j)
    lookup empty _ ()
    lookup {ys = ys} (extend h _) zero _ rewrite ++-unit ys = h
    lookup {α} {ys} {ds = ds} (extend {x} {xs} _ p) (suc j) (rise b) =
      subst (λ z → let i = requested ds (length z) in AtFamily α i (inputs s i z) (get d xs j))
        (++-assoc ys (x ∷ []) (prefix j (get d xs))) (lookup p j b)

    entry : ∀ {ds} → Chain ds α [] xs → ∀ j → j < length xs →
      AtFamily α (requested ds j) (inputs s (requested ds j) (prefix j (get d xs))) (get d xs j)
    entry {α} {xs} {ds} p j b = subst (λ i → AtFamily α i (inputs s i (prefix j (get d xs))) (get d xs j))
      (cong (requested ds) (size j (get d xs))) (lookup p j b)

  -- Require the function at all valid arguments, including those
  -- that never occur in a test run.
  Valid : Indices X → List Operation → Algebra X → Set (ℓ ⊔ k)
  Valid α fs f = ∀ {g} j → at fs j ≡ hit g → ∀ xs → length xs ≡ arity g → Chain (profile g) α [] xs →
    AtFamily α (family g) (Eval.values d f xs (indices g)) (f j xs)

  module InterpretIn {α : Indices X} {fs : List Operation} {f : Algebra X} (valid : Valid α fs f)
      {Γ : Context} {xs old : List X}
      (field-at : ∀ a j → j < limit Γ a →
        AtFamily α (number Γ a j) (Eval.terms d f (locals d xs old) (domain Γ a j)) (locals d xs old a j)) where
    private
      module V = Eval d f
      module S = Instantiate d f xs old
      ρ = locals d xs old
      applies : ∀ ts → length (V.terms ρ ts) ≡ length ts
      applies [] = refl
      applies (t ∷ ts) = cong suc (applies ts)

      more : ∀ ps t → V.terms ρ (ps ++ (t ∷ [])) ≡ V.terms ρ ps ++ (V.term ρ t ∷ [])
      more [] t = refl
      more (p ∷ ps) t = cong (V.term ρ p ∷_) (more ps t)

    mutual
      sound : Derives fs Γ t j ps → AtFamily α j (V.terms ρ ps) (V.term ρ t)
      sound (variable′ {j} {a} p) = field-at a j p
      sound (invoke {j} {f = g} {ts} e l p) =
        subst (λ ys → AtFamily α (family g) ys (f j (V.terms ρ ts))) (sym (S.application ts (indices g)))
          (valid j e (V.terms ρ ts) (trans (applies ts) l) (spine-sound p))

      spine-sound : ∀ {ds} → Arguments fs Γ ds m ps ts → Chain ds (α ∙ V.reindex m xs) (V.terms ρ ps) (V.terms ρ ts)
      spine-sound done = empty
      spine-sound {m} {ds = ds} (next {t} {ps} h p) =
        let j′ = requested ds (length ps)
            z = V.term ρ t
            β = α ∙ V.reindex m xs
            x = subst (λ zs → AtFamily α j′ zs z) (S.supplied-type m j′ (inputs s j′ ps)) (sound h)
            y = subst (λ qs → AtFamily β j′ qs z) (V.domains ρ s j′ ps) x
        in extend (subst (λ i → AtFamily β i (inputs s i (V.terms ρ ps)) z) (cong (requested ds) (sym (applies ps))) y)
          (subst (λ ys → Chain ds β ys _) (more ps t) (spine-sound p))

    length-ok = applies

  private
    vars : ∀ {f : Algebra X} ρ i σ → Eval.terms d f ρ (prefix i σ) ≡ prefix i (Eval.term d f ρ ∘ σ)
    vars ρ zero σ = refl
    vars {f} ρ (suc i) σ = cong (Eval.term d f ρ (σ 0) ∷_) (vars {f} ρ i (σ ∘ suc))

  module Interpret {α : Indices X} {fs : List Operation} {f : Algebra X} (valid : Valid α fs f)
      (base : Families) {ds : Domains} {xs old : List X}
      (args : Chain ds (α ∙ Eval.image d f base (get d old)) [] xs) (held : Values α [] old) where
    private
      module V = Eval d f
      module S = Instantiate d f xs old
      ρ = locals d xs old
      Γ = parameterized ds base (length xs) (length old)
      field-at : ∀ a j → j < limit Γ a → AtFamily α (number Γ a j) (V.terms ρ (domain Γ a j)) (ρ a j)
      field-at parameter j p rewrite S.abstracted base (requested ds j) (inputs s (requested ds j) (variables j))
        | V.domains ρ s (requested ds j) (variables j) | vars {f} ρ j (slot parameter) = entry args j p
      field-at outer j p rewrite V.domains ρ s j (prefix j (slot outer)) | vars {f} ρ j (slot outer) = entry held j p

    open InterpretIn {α} {fs} {f} valid {Γ} {xs} {old} field-at public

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
  Reindexes α β = ∀ j → j < suc (last-family s) → ∀ ys → length ys ≡ arity-of s j →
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
      operation : ∀ {bs u} → Replace.Aligned s fs′ bs u fs′ bs →
        Valid (next-map u) fs′ (V.replace (V.held u xs) bs)
      operation {bs} {u} ok {g} j e ys l args =
        subst (λ z → AtFamily α (family g) z (V.replace (V.held u xs) bs j ys))
          (B.bound u (family g) (indices g)) (body (Replace.lookup s fs′ bs u ok j e))
        where
        old = project (leading u) xs []
        module B = Instantiate.Using d f ys old bs
        module T = Replace s fs′ bs u
        agrees : ∀ b → V.term (locals d ys old) (T.applied g b) ≡ V.apply (V.held u xs) b ys
        agrees (ref i) = cong (f i) (Instantiate.actuals d f ys old l)
        agrees (lambda _) = refl

        body : ∀ {b} → T.Implements g b →
          AtFamily α (family g) (V.terms (locals d ys old) (T.required g)) (V.apply (V.held u xs) b ys)
        body {b} (_ , q) =
          subst (AtFamily α (family g) (V.terms (locals d ys old) (T.required g))) (agrees b)
            (Interpret.sound {α} {fs′} {f} (operations-ok p) u args (previous (leading u))
              (subst (λ Γ → Derives fs′ Γ (T.applied g b) (family g) (T.required g))
                (sym (cong₂ (parameterized (profile g) u) l (size-held (leading u)))) q))

      each-family : ∀ u → Reindex.Formed s u → Reindexes α (V.reindex u xs)
      each-family retain _ = unit
      each-family u@(redirect a rows) ok j b ys l p′ =
        let len , typed = Reindex.lookup s {a} {rows} ok j b
            module J = Interpret {α} {fs′} {f} (operations-ok p) u p′ (previous a)
            args = subst (λ Γ → SpineAt fs′ Γ retain [] (row rows j))
              (sym (cong₂ (context u) l (size-held a))) typed
        in trans (J.length-ok _) len , J.spine-sound args

    reindexes : ∀ {c} → Site.Supplied s c → Reindexes α (V.reindex (families c) xs)
    reindexes Site.kept = unit
    reindexes (Site.supplied {m = m} ok _ _ _) = each-family m ok

    -- Project the actual input of the call before checking how
    -- its result will be used.
    accepts : ∀ {c} → Site.Supplied s c → let ys , g = V.advance c xs in Input (next-map (families c)) ys g
    accepts Site.kept = p
    accepts (Site.supplied {ts} {bs} {m} _ l h hs) = supply′ (trans (I.length-ok ts) l)
      (I.spine-sound (subst (λ i → SpineAt fs′ (plain i) m [] ts) (sym (arity-ok p)) h))
      (operation hs)

    -- This type can differ from the enclosing motive. The only
    -- allowed dependency on the child is its instantiated type.
    specializes : ∀ {c} (h : Site.Supplied s c) →
      motive (accepts h) ≡ α n (V.values xs (Site.child s c))
    specializes Site.kept = refl
    specializes (Site.supplied {ts} {bs} {m} _ _ _ _) =
      cong (α n) (sym (Instantiate.Using.Result.specialized d f xs [] bs m n ts (result s)))

    converts : ∀ {c} (h : Site.Checked s c) → pending c ≡ forward → motive (accepts (fst h)) ≡ motive p
    converts {c} (h , ok) forward′ =
      trans (specializes h) (cong (α n ∘ V.values xs)
        (subst (Post.Completes s (Site.child s c)) forward′ ok))

    -- Interpret each local in the same caller environment, including
    -- dependencies on earlier results. A single return opens one slot.
    Local : List X → SlotType → X → Set k
    Local ys (i , ps) = AtFamily α i (V.terms (locals d xs ys) ps)

    ReceivingAt : List SlotType → List X → Set k
    ReceivingAt ds ys = ∀ j → j < length ds → Local ys (lookup-slot ds j) (get d ys j)

    module Receiving (ds : List SlotType) (ys : List X) (at-result : ReceivingAt ds ys) where
      private
        module S = Instantiate d f xs ys
        Γ = received n ds
        ρ = locals d xs ys

        field-at : ∀ a j → j < limit Γ a → AtFamily α (number Γ a j) (V.terms ρ (domain Γ a j)) (ρ a j)
        field-at parameter j l rewrite V.domains ρ s j (variables j) | vars {f} ρ j (slot parameter) =
          entry (fields p) j (subst (j <_) (sym (arity-ok p)) l)
        field-at outer j l = at-result j l

      open InterpretIn {α} {fs′} {f} (operations-ok p) {Γ} {xs} {ys} field-at public using (sound)

      apply-body : ∀ {u} → Derives fs′ Γ u n (weaken (result s)) → R n (motive p) (V.term ρ u)
      apply-body {u} h = subst (λ vs → AtFamily α n vs (V.term ρ u)) (S.opened (result s)) (sound h)

    module Returning (ps : List Expr) {y : X} (received′ : AtFamily α n (V.values xs ps) y) where
      private
        module Q = Post s ps
        module S = Instantiate d f xs (y ∷ [])
        ρ = locals d xs (y ∷ [])
        r = V.term ρ
        single : ReceivingAt ((n , weaken ps) ∷ []) (y ∷ [])
        single zero _ rewrite S.opened ps = received′
        single (suc _) (rise ())
        module BodyAt = Receiving ((n , weaken ps) ∷ []) (y ∷ []) single
      open BodyAt public using (apply-body)

      -- Keep the typing of *each* intermediate value, including
      -- the indices which refer to the neutral child result.
      Typed : ∀ {zs us t} → List X → Q.Sequence zs us t → Set k
      Typed {t = t} vs (Q.yield _) = R n (motive p) (V.term (locals d xs vs) t)
      Typed vs (Q.bind {u = u} {i} {qs} _ q) =
        let z = V.term (locals d xs vs) u
        in AtFamily α i (V.terms ρ qs) z × Typed (vs ++ (z ∷ [])) q

      verified : ∀ {zs us t} (q : Q.Sequence zs us t) → Typed (map r zs) q
      verified {zs} {t = t} (Q.yield h) = subst (R n (motive p)) (S.expanded zs t) (apply-body h)
      verified {zs} (Q.bind {u = u} {i} {qs} h q) =
        let eq = S.expanded zs u
            more = trans (spine-map r zs (expand zs u ∷ [])) (cong (λ z → map r zs ++ (z ∷ [])) eq)
        in subst (AtFamily α i (V.terms ρ qs)) eq (BodyAt.sound h) ,
           subst (λ vs → Typed vs q) more (verified q)

      result-ok : ∀ {zs us t vs} (q : Q.Sequence zs us t) → Typed vs q →
        R n (motive p) (V.run xs vs us t)
      result-ok (Q.yield _) h = h
      result-ok (Q.bind _ q) (_ , h) = result-ok q h

    restore : ∀ {c y} (h : Site.Checked s c) → R n (motive (accepts (fst h))) y →
      R n (motive p) (V.unwind (pending c) xs y)
    restore {c} {y} (h , ok) hy = restore-to (pending c) ok
      where
      received′ = subst (λ zs → R n zs y) (specializes h) hy
      restore-to : ∀ k → Post.Completes s (Site.child s c) k → R n (motive p) (V.unwind k xs y)
      restore-to forward eq = subst (λ ps → R n (α n (V.values xs ps)) y) eq received′
      restore-to (continue _ _ _) (_ , q) =
        let module Back = Returning (Site.child s c) {y} received′
        in Back.result-ok q (Back.verified q)

-- Use the syntax itself as the fibre. This turns the relational
-- theorem into an ordinary source typing derivation at free variables.
module SourceIn (s : Signature) (Γ : Context)
    (parameter-at : ∀ {j} → j < count s →
      Typing.Derives s (operations s) Γ (arg j) j (inputs s j (variables j))) where
  open Typing s
  open import Arithmetic.Natural using (_≤_; ≤-refl; ≤-trans; ≤-step)
  private
    fs = operations s
    n = count s
  Member : ℕ → List Expr → Expr → Set
  Member i ps t = Derives fs Γ t i ps
  module F = AtIndex absent Member s
  open F using (Values; empty; extend)

  private
    as-spine : ∀ {ds ps xs} → F.Chain ds unchanged ps xs → Arguments fs Γ ds retain ps xs
    as-spine empty = done
    as-spine (extend h hs) = next h (as-spine hs)

    snoc : ∀ {ps xs t} → Values unchanged ps xs → Member (length (ps ++ xs)) (inputs s (length (ps ++ xs)) (ps ++ xs)) t →
      Values unchanged ps (xs ++ (t ∷ []))
    snoc empty h = extend (subst (λ ys → Member (length ys) (inputs s (length ys) ys) _) (++-unit _) h) empty
    snoc {ps} (extend {x} {xs} h hs) p = extend h
      (snoc hs (subst (λ ys → Member (length ys) (inputs s (length ys) ys) _) (sym (++-assoc ps (x ∷ []) xs)) p))

    last : ∀ j (ρ : ℕ → Expr) → prefix j ρ ++ (ρ j ∷ []) ≡ prefix (suc j) ρ
    last zero ρ = refl
    last (suc j) ρ = cong (ρ 0 ∷_) (last j (ρ ∘ suc))

    fields : ∀ j → j ≤ n → Values unchanged [] (variables j)
    fields zero _ = empty
    fields (suc j) p = subst (Values unchanged []) (last j (slot parameter))
      (snoc (fields j (≤-trans (≤-step (≤-refl j)) p))
        (subst (λ i → Member i (inputs s i (variables j)) (arg j)) (sym (size j (slot parameter))) (parameter-at p)))

    identity : F.Valid unchanged fs use
    identity j e xs l h = invoke e l (as-spine h)

  initial : F.Input unchanged (variables n) use
  initial = F.supply′ (size n (slot parameter)) (fields n (≤-refl n)) identity

module Free (s : Signature) where
  open Typing s
  private n = count s

  open SourceIn s (plain n) (λ h → variable′ {a = parameter} h) public
  module Await (ps : List Expr) = SourceIn s (waiting n ps) (λ h → variable′ {a = parameter} h)

  private
    first : ∀ {i j} → i < j → ∀ ρ → get absent (prefix j ρ) i ≡ ρ i
    first {zero} {suc j} _ ρ = refl
    first {suc i} {suc j} (rise p) ρ = first p (ρ ∘ suc)

    module Fix (ρ : Origin → ℕ → Expr) (id-at : ∀ {j} → j < n → ρ parameter j ≡ arg j) where
      mutual
        fixed : ∀ {gs t i ps} → Has gs n t i ps → Symbolic.term ρ t ≡ t
        fixed (variable′ {a = parameter} p) = id-at p
        fixed (variable′ {a = outer} ())
        fixed (invoke {j} _ _ hs) = cong (use j) (fixed-args hs)

        fixed-args : ∀ {gs ds ps ts} → Arguments gs (plain n) ds retain ps ts → Symbolic.terms ρ ts ≡ ts
        fixed-args done = refl
        fixed-args (next h p) = cong₂ _∷_ (fixed h) (fixed-args p)

  declared : Header.Formed s → F.Input.motive initial ≡ result s
  declared h = Fix.fixed-args (locals absent (variables n) []) (λ p → first p (slot parameter))
    (Header.Formed.motive h)

  weakened : Header.Formed s → weaken (result s) ≡ result s
  weakened h = Fix.fixed-args (both (slot parameter) (λ _ → absent)) (λ _ → refl) (Header.Formed.motive h)
