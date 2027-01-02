{-# OPTIONS --safe --without-K #-}

-- Instantiating an operation body commutes with changing its ambient
-- values. No function equality, closed inhabitants or injectivity of
-- the substitution are needed.
module Inference.Program.OperandSubstitution where

open import Foundation
open import Inference.Program.Operands

private
  variable
    ℓ k : Level
    X : Set ℓ
    Y : Set k

spine-map : (r : X → Y) (xs ys : List X) →
  map r (xs ++ ys) ≡ map r xs ++ map r ys
spine-map r [] ys = refl
spine-map r (x ∷ xs) ys = cong (r x ∷_) (spine-map r xs ys)

module Map {ℓ k} {X : Set ℓ} {Y : Set k} {d : X} {e : Y} (r : X → Y) (base : r d ≡ e) where
  selects : ∀ xs j → r (get d xs j) ≡ get e (map r xs) j
  selects [] j = base
  selects (x ∷ xs) zero = refl
  selects (x ∷ xs) (suc j) = selects xs j

  Preserves : Algebra X → Algebra Y → Set (ℓ ⊔ k)
  Preserves f g = ∀ j xs → r (f j xs) ≡ g j (map r xs)

  together : ∀ {p q : ℕ → X} {u v : ℕ → Y} → (∀ j → r (p j) ≡ u j) → (∀ j → r (q j) ≡ v j) →
    ∀ a j → r (both p q a j) ≡ both u v a j
  together h k parameter j = h j
  together h k outer j = k j

  Moves : Indices X → Indices Y → Set (ℓ ⊔ k)
  Moves u v = ∀ j xs → map r (u j xs) ≡ v j (map r xs)

  module Along {f : Algebra X} {g : Algebra Y} (h : Preserves f g) where
    private
      module A = Eval d f
      module B = Eval e g

    mutual
      term : ∀ {ρ τ} → (∀ a j → r (ρ a j) ≡ τ a j) → ∀ t →
        r (A.term ρ t) ≡ B.term τ t
      term p absent = base
      term p (slot a j) = p a j
      term p (use j ts) = trans (h j _) (cong (g j) (terms p ts))

      terms : ∀ {ρ τ} → (∀ a j → r (ρ a j) ≡ τ a j) → ∀ ts →
        map r (A.terms ρ ts) ≡ B.terms τ ts
      terms p [] = refl
      terms p (t ∷ ts) = cong₂ _∷_ (term p t) (terms p ts)

    values : ∀ xs ts → map r (A.values xs ts) ≡ B.values (map r xs) ts
    values xs = terms (together (selects xs) (selects []))

    applies : ∀ {σ τ} → (∀ j → r (σ j) ≡ τ j) → ∀ b xs → r (A.apply σ b xs) ≡ B.apply τ b (map r xs)
    applies p (ref j) = h j
    applies p (lambda t) xs = term (together (selects xs) p) t

    replace : ∀ {σ τ} → (∀ j → r (σ j) ≡ τ j) → ∀ bs → Preserves (A.replace σ bs) (B.replace τ bs)
    replace p bs j = applies p (get (lambda absent) bs j)

    image : ∀ {σ τ} → (∀ j → r (σ j) ≡ τ j) → ∀ m → Moves (A.image m σ) (B.image m τ)
    image p retain j xs = refl
    image p (redirect a rows) j xs = terms (together (selects xs) p) (row rows j)

    held : ∀ m xs j → r (A.held m xs j) ≡ B.held m (map r xs) j
    held m xs with leading m
    ... | inherit = selects []
    ... | constant = selects xs

    reindex : ∀ m xs → Moves (A.reindex m xs) (B.reindex m (map r xs))
    reindex m xs = image (held m xs) m

    -- A further substitution visits all fields and every callback.
    -- This is a pointwise law, also when several slots are identified.
    advance : ∀ c xs →
      let x = A.advance c xs
          y = B.advance c (map r xs)
      in (map r (fst x) ≡ fst y) × Preserves (snd x) (snd y)
    advance preserve xs = refl , h
    advance (provide m ts bs _) xs = values xs ts , replace (held m xs) bs

    run : ∀ xs ys us t → r (A.run xs ys us t) ≡ B.run (map r xs) (map r ys) us t
    run xs ys [] t = term (together (selects xs) (selects ys)) t
    run xs ys (u ∷ us) t =
      let z = A.term (locals d xs ys) u
          p = term (together (selects xs) (selects ys)) u
      in trans (run xs (ys ++ (z ∷ [])) us t) (cong (λ zs → B.run (map r xs) zs us t)
        (trans (spine-map r ys (z ∷ [])) (cong (λ v → map r ys ++ (v ∷ [])) p)))

    unwind : ∀ k xs y → r (A.unwind k xs y) ≡ B.unwind k (map r xs) (r y)
    unwind forward xs y = refl
    unwind (continue _ us t) xs y = run xs (y ∷ []) us t

  -- Both a chain prefix and a branching request carry the same
  -- dependent fields, operations, and composite reindexing.
  Related : Fibre X → Fibre Y → Set (ℓ ⊔ k)
  Related (xs , f , α) (ys , g , β) = (map r xs ≡ ys) × Preserves f g × Moves α β

  goal-law : ∀ s u v → Related u v → map r (goal d s u) ≡ goal e s v
  goal-law s (xs , f , α) (_ , g , β) (refl , h , moves) =
    trans (moves (count s) (Eval.values d f xs (result s)))
      (cong (β (count s)) (Along.values {f = f} {g = g} h xs (result s)))

  shifted : ∀ u v → Related u v → ∀ c → Related (shift d u c) (shift e v c)
  shifted (xs , f , α) (_ , g , β) (refl , h , moves) c =
    let module A = Along {f = f} {g = g} h
        ys , valid = A.advance c xs
    in ys , valid , λ j ts →
      trans (moves j (Eval.reindex d f (families c) xs j ts))
        (cong (β j) (A.reindex (families c) xs j ts))

-- Ordinary substitution assigns both groups of slots. Opening a
-- return expression keeps all its formal parameters as variables.
module Read {ℓ} {X : Set ℓ} (d : X) (f : Algebra X) (ρ : Origin → ℕ → X) where
  private
    module V = Eval d f
    r = V.term ρ
  as-map : ∀ ts → V.terms ρ ts ≡ map r ts
  as-map [] = refl
  as-map (t ∷ ts) = cong (r t ∷_) (as-map ts)

  interprets : Map.Preserves {d = absent} {e = d} r refl use f
  interprets j ts = cong (f j) (as-map ts)

module Instantiate {ℓ} {X : Set ℓ} (d : X) (f : Algebra X) (xs old : List X) where
  private
    module V = Eval d f
    ρ = locals d xs old
    r = V.term ρ
    module M = Map {d = absent} {e = d} r refl
  open Read d f ρ public
  private module Base = M.Along {use} {f} interprets

  supplied : ∀ {n} → length xs ≡ n → map r (variables n) ≡ xs
  supplied refl = restored xs (slot parameter) (λ _ → refl)
    where
    restored : ∀ ys σ → (∀ j → r (σ j) ≡ get d ys j) → map r (prefix (length ys) σ) ≡ ys
    restored [] σ h = refl
    restored (x ∷ ys) σ h = cong₂ _∷_ (h 0) (restored ys (σ ∘ suc) (λ j → h (suc j)))

  -- Conversion checks expand lets. Evaluation instead extends the
  -- environment with each value. Both see the very same child.
  opened : ∀ ps → V.terms ρ (weaken ps) ≡ V.values xs ps
  opened ps = trans (as-map _) (Base.terms (M.together {slot parameter} {λ _ → absent}
    {get d xs} {get d []} (λ _ → refl) (λ _ → refl)) ps)

  expanded : ∀ bs t → r (expand bs t) ≡ V.term (locals d xs (map r bs)) t
  expanded bs t = Base.term (M.together {slot parameter} {get absent bs}
    {get d xs} {get d (map r bs)} (λ _ → refl) (M.selects bs)) t

  -- Reading fresh variables in order gives back the entire actual spine.
  actuals : ∀ {n} → length xs ≡ n → V.terms ρ (variables n) ≡ xs
  actuals l = trans (as-map _) (supplied l)

  application : ∀ ts ps → V.terms ρ (Symbolic.values ts ps) ≡ V.values (V.terms ρ ts) ps
  application ts ps = trans (as-map _) (trans (Base.values ts ps)
    (cong (λ ys → V.values ys ps) (sym (as-map ts))))

  -- Substitution acts on family applications by the same rule as
  -- on terms. In a binder we look up the saved fields in 'old'.
  abstracted : ∀ m j ts →
    V.terms ρ (Symbolic.image m (slot outer) j ts) ≡ V.image m (get d old) j (V.terms ρ ts)
  abstracted m j ts = trans (as-map _) (trans (Base.image {slot outer} {get d old} (λ _ → refl) m j ts)
    (cong (V.image m (get d old) j) (sym (as-map ts))))

  -- At a call site the saved fields are instead the current fields.
  matching : ∀ m j → r (ambient m j) ≡ V.held m xs j
  matching m j with leading m
  ... | inherit = refl
  ... | constant = refl

  supplied-type : ∀ m j ts →
    V.terms ρ (Symbolic.image m (ambient m) j ts) ≡ V.reindex m xs j (V.terms ρ ts)
  supplied-type m j ts = trans (as-map _) (trans (Base.image {ambient m} {V.held m xs} (matching m) m j ts)
    (cong (V.reindex m xs j) (sym (as-map ts))))

  module Using (bs : List Body) where
    private
      module A = Eval absent (Symbolic.replace (slot outer) bs)
      module B = Eval d (V.replace (get d old) bs)
      module Changed = M.Along {Symbolic.replace (slot outer) bs} {V.replace (get d old) bs}
        (Base.replace {slot outer} {get d old} (λ _ → refl) bs)

    -- Fresh callback arguments and captured fields can have the
    -- same ordinal. The first interpretation keeps them separate.
    bound : ∀ m j ps →
      V.terms ρ (Symbolic.image m (slot outer) j (A.terms (both (slot parameter) (λ _ → absent)) ps)) ≡
      V.image m (get d old) j (B.values xs ps)
    bound m j ps = trans (abstracted m j _) (cong (V.image m (get d old) j)
      (trans (as-map _) (Changed.terms (M.together {slot parameter} {λ _ → absent}
        {get d xs} {get d []} (λ _ → refl) (λ _ → refl)) ps)))

    module Result (m : Families) where
      private
        module U = Eval absent (Symbolic.replace (ambient m) bs)
        module W = Eval d (V.replace (V.held m xs) bs)
        module New = M.Along {Symbolic.replace (ambient m) bs} {V.replace (V.held m xs) bs}
          (Base.replace {ambient m} {V.held m xs} (matching m) bs)

      specialized : ∀ j ts ps →
        V.terms ρ (Symbolic.image m (ambient m) j (U.values ts ps)) ≡
        V.reindex m xs j (W.values (V.terms ρ ts) ps)
      specialized j ts ps = trans (supplied-type m j _) (cong (V.reindex m xs j)
        (trans (as-map _) (trans (New.values ts ps)
          (cong (λ ys → W.values ys ps) (sym (as-map ts))))))
