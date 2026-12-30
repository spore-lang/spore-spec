{-# OPTIONS --safe --without-K --two-level #-}

-- Reconstruct the nested kernel expression. Each source occurrence
-- supplies an expansion at its own binder, before the enclosing beta.
module Cartesian.ExpressionKernel where

open import Cartesian.Expression
open import Cartesian.Decision using (decided; Decide)
open import Cartesian.CallDefinitions using (module Compile; module Shape)
open import Cartesian.CallLocals using (module Keys)
open import Agda.Primitive using (SSetω)
import Kernel.Spine as S
import Syntax as K
import Model as M

-- A realization of the two constructors in a caller. No equation is
-- required between distinct variable positions or proof witnesses.
record Frame (Γ : List Code) {g} (Δ : K.Ctx g) : SSetω where
  ν = types Γ
  open Small Γ
  field
    T : ∀ u → .(p : ValidType u) → K.Ty Δ lzero
    read : ∀ u x → .(h : IsValue ν u x) → K.Tm Δ (T u (fst h))

  -- Erase only the evidence of classification. The value or proof
  -- selected by the actual position is still relevant.
  val : ∀ u x → (h : IsValue ν u x) → K.Tm Δ (T u (fst h))
  val u x h = read u x h

  field
    lists : ∀ u h → K._≈_ (K.List (T u h)) (T (list ∙ u) (list-type u h))
    empty-list : ∀ u h → K._≃_ (K.cast (lists u h) K.nil) (val (list ∙ u) (nil u) (nil-value u h))
    list-item : ∀ u x xs h k →
      K._≃_ (K.cast (lists u (fst h)) (K.item (val u x h)
        (K.cast (K.rev (lists u (fst h))) (val (list ∙ u) xs k))))
        (val (list ∙ u) (cons u x xs) (item-value u x xs h k))
    ids : ∀ u x y h k → K._≈_ (K.Id (val u x h) (val u y k))
      (T (id-type ∙ u ∙ x ∙ y) (id-type-of u x y h k))
    identity : ∀ u x h → K._≃_ (K.cast (ids u x x h h) (K.refl (val u x h)))
      (val (id-type ∙ u ∙ x ∙ x) (self u x) (refl-value u x h))

  -- There is one value for a proof. A binder specifically expecting
  -- an identity only changes its presentation, never its source slot.
  prf : ∀ u x y h k q → IsProof ν u x y q → K.Tm Δ (K.Id (val u x h) (val u y k))
  prf u x y h k q e =
    K.cast (K.rev (ids u x y h k)) (val (id-type ∙ u ∙ x ∙ y) q (id-type-of u x y h k , e))

module InFrame {Γ g} {Δ : K.Ctx g} (frame : Frame Γ Δ) where
  open Frame frame
  open Keys ν
  open Compile ν T val prf public using (is-type; is-id; term; carrier; Replacement; replace-by) renaming (Valid to Domain)
  open Compile ν T val prf using (Replacements;
    readback; expand; build; Reads; as-local; as-list)

  open Replacement public
  open Small Γ
  private
    absurd : {A : SSetω} → ⊥ → A
    absurd ()

    not-sort : ∀ u → ValidType u → u ≡ type → ⊥
    not-sort .type () refl

    at-point : ∀ p → K.Tm Δ (T (Point.u p) (fst (Point.h p)))
    at-point p = val (Point.u p) (Point.x p) (Point.h p)

  Render : Code → SSetω
  Render z = ∀ {v} → z ≡ v → Replacement v

  -- Transport first in the discrete table of positions. A variable
  -- can flow between a generic binder and an explicit Id binder in
  -- either direction. No comparison of its inhabitants is involved.
  from-value : ∀ {u x} (h : IsValue ν u x) → S.Expansion (val u x h) → Render x
  as-type (from-value {u} h r eq) l =
    absurd (not-sort u (fst h) (inj (trans (snd h) (trans (cong ν eq) (sym l)))))
  as-term (from-value h r eq) (is-type l) f =
    S.move point? at-point (point-equal (point _ _ h) (point _ _ (l , f)) eq) r
  as-term (from-value h r eq) (is-id {u} {x} {y} l m) f =
    S.convert (K.rev (ids u x y l m)) (S.move point? at-point
      (point-equal (point _ _ h) (point _ _ (id-type-of u x y l m , f)) eq) r)

  transport : ∀ {k t x} (a : Domain k t) e → S.Expansion (term a x e) → Render x
  transport (is-type h) e r = from-value (h , e) r
  transport (is-id {u} {x} {y} h k) e (S.expands b p) =
    let c = ids u x y h k
        v = id-type-of u x y h k , e
    in from-value v (S.expands (K.cast c b)
      (K.then-eq (K.cast-cong c p) (K.cast-back c (val _ _ v))))

  private
    from-read : ∀ {t n A} {z : K.Tm Δ A} {x} → Reads t n z → n ≡ hit x →
      S.Expansion z → Render x
    from-read (as-local a e _ p) q r eq = transport a e r (trans (inj (trans p q)) eq)
    from-read (as-list {u} (is-type h) _ p) q (S.expands b e) eq =
      from-value (nil-value u h)
        (S.expands (K.cast (lists u h) b) (K.then-eq (K.cast-cong (lists u h) e) (empty-list u h)))
        (trans (inj (trans p q)) eq)

  -- At a call site the whole expansion is indexed by the actual
  -- solution, including the inferred arguments at their own positions.
  combine : ∀ key p → ⦃ plan : Shape.Builds p ⦄ → ∀ args₀ want
    (d : In.Apply.Derivation ν (signature p) args₀ want) →
    Replacements (fst d ++ actuals args₀) → ∀ {z} →
    reduced (Read.call ν key p args₀ want d) ≡ hit z → Render z
  combine key p ⦃ plan ⦄ args₀ want d rs h =
    let a = expand p ⦃ plan ⦄ args₀ want d rs
        e = readback p ⦃ plan ⦄ key args₀ want d
    in from-read e h (S.expands (S.expression a)
      (K.then-eq (S.contracts a) (Applied.reduces (build {p} plan) args₀ (want , d))))

  -- A reflexivity argument can itself be an unreduced application.
  reflexive-argument : ∀ u x (h : IsValue ν u x) →
    S.TypeExpansion (T u (fst h)) → S.Expansion (val u x h) → Render (self u x)
  reflexive-argument u x h (S.expands-type A c) x′ =
    let e = S.contracts x′
        a = ids u x x h h
        b = S.expression x′
        z = K.cast (K.rev (K.Id-cast (K.rev c))) (K.refl (K.cast (K.rev c) b))
        r = S.expands (K.cast a (K.cast (K.Id-cong e e) z))
          (K.then-eq (K.cast-cong a (K.then-eq
            (K.cast-cong (K.Id-cong e e) (K.refl-cast (K.rev c) b)) (K.refl-cong e))) (identity u x h))
    in from-value {x = self u x} (refl-value u x h) r

  -- A type input may be a compound expression whose endpoints are
  -- themselves open calls. Move its from-type only along equality
  -- of the discrete code paired with its unique lookup evidence.
  private
    TypeKey = Σ Code ValidType
    same-key : ∀ (a b : TypeKey) → fst a ≡ fst b → a ≡ b
    same-key (u , p) (.u , q) refl = cong (u ,_) (decided (choice codes) p q)

    key? : Decide TypeKey
    key? a b with codes (fst a) (fst b)
    ... | yes h = yes (same-key a b h)
    ... | no n = no (n ∘ cong fst)

  small-domain : ∀ {k t} → Domain k t → ValidType t
  small-domain (is-type h) = h
  small-domain (is-id {u} {x} {y} h k) = id-type-of u x y h k

  private
    from-type : ∀ {u} → (∀ {t} → hit t ≡ ν u → t ≡ type) →
      (∀ h → S.TypeExpansion (T u h)) → Render u
    as-type (from-type {u} _ a {v} eq) h =
      let p = trans h (cong ν (sym eq))
          S.expands-type A c = a p
          b = K.at-key key? (λ r → T (fst r) (snd r)) (same-key (u , p) (v , h) eq)
      in S.expands-type A (K.chain c b)
    as-term (from-type only _ eq) d e =
      absurd (not-sort _ (small-domain d) (only (trans e (cong ν (sym eq)))))

  list-form : ∀ {u} → Replacement u → Render (list ∙ u)
  list-form {u} a = from-type (only-list u) λ h →
    let p = element-type u h
        S.expands-type A c = as-type a p
    in S.expands-type (K.List A) (K.chain (K.List-cong c) (lists u p))

  id-form-at : ∀ {u x y} → Replacement u → Replacement x → Replacement y →
    Render (id-type ∙ u ∙ x ∙ y)
  id-form-at {u} {x} {y} a l r = from-type (only-id u x y) λ p →
    let h , k = endpoints u x y p
        S.expands-type A c = as-type a (fst h)
        S.expands v e = as-term l (is-type (fst h)) (snd h)
        S.expands w f = as-term r (is-type (fst k)) (snd k)
    in S.expands-type (K.Id (K.cast (K.rev c) v) (K.cast (K.rev c) w))
      (K.chain (K.rev (K.Id-cast (K.rev c))) (K.chain (K.Id-cong e f) (ids u x y h k)))

  literal-list : ∀ {u} → Replacement u → Render (nil u)
  as-type (literal-list {u} a eq) h =
    absurd (bad (fst (classifier-of (list ∙ u) (ν u) (trans h (cong ν (sym eq))))))
    where
      bad : type ≡ list ∙ u → ⊥
      bad ()
  as-term (literal-list {u} a eq) d e =
    let h = snd (classifier-of (list ∙ u) (ν u) (trans e (cong ν (sym eq))))
        S.expands-type A c = as-type a h
        v = K.cast (K.List-cong c) K.nil
        r = S.expands (K.cast (lists u h) v)
          (K.then-eq (K.cast-cong (lists u h) (K.cast-nil c)) (empty-list u h))
    in as-term (from-value (nil-value u h) r eq) d e

  literal-item : ∀ {u x xs} → Replacement u → Replacement x → Replacement xs → Render (cons u x xs)
  as-type (literal-item {u} {x} {xs} _ _ _ eq) h =
    absurd (bad (item-type u x xs (trans h (cong ν (sym eq)))))
    where
      bad : type ≡ list ∙ u → ⊥
      bad ()
  as-term (literal-item {u} {x} {xs} a v vs eq) d e =
    let q = trans e (cong ν (sym eq))
        h , k = elements u u x xs (trans (cong hit (sym (item-type u x xs q))) q)
        S.expands-type A c = as-type a (fst h)
        l = lists u (fst h)
        S.expands z b = as-term v (is-type (fst h)) (snd h)
        S.expands zs bs = S.convert (K.rev l) (as-term vs (is-type (fst k)) (snd k))
        z′ = K.cast (K.rev c) z
        zs′ = K.cast (K.rev (K.List-cong c)) zs
        r = K.cast (K.List-cong c) (K.item z′ zs′)
        step = K.then-eq (K.cast-item c z′ zs′)
          (K.item-cong (K.then-eq (K.cast-back c z) b) (K.then-eq (K.cast-back (K.List-cong c) zs) bs))
        proof = S.expands (K.cast l r) (K.then-eq (K.cast-cong l step) (list-item u x xs h k))
    in as-term (from-value (item-value u x xs h k) proof eq) d e

  literal-refl : ∀ {u x} → Replacement u → Replacement x → Render (self u x)
  as-type (literal-refl {u} {x} _ _ eq) h = absurd (bad (fst (self-type u x (trans h (cong ν (sym eq))))))
    where
      bad : type ≡ id-type ∙ u ∙ x ∙ x → ⊥
      bad ()
  as-term (literal-refl {u} {x} a v eq) d e =
    let h = fst (endpoints u x x (snd (self-type u x (trans e (cong ν (sym eq))))))
        r = reflexive-argument u x h (as-type a (fst h)) (as-term v (is-type (fst h)) (snd h))
    in as-term (r eq) d e

  -- The equality is in the chosen fibre including when it is a
  -- proof type. Substitution can identify slots but need not do so.
  module Target (u z : Code) (h : ν z ≡ hit u) (r : Render z) where
    module AtType {k} (a : Domain k u) where
      target = term a z (sym h)
      open S.Expansion (as-term (r refl) a (sym h))
        public using (contracts) renaming (expression to application)
      after : ∀ {l} {Ω : K.Ctx l} (σ : K.Sub Ω Δ) (γ : M.Env Ω) →
        M.sound (K._⟨_⟩ application σ) γ ≡ M.sound (K._⟨_⟩ target σ) γ
      after σ γ = cong (λ (f : (ρ : M.Env Δ) → M.interpret (carrier a) ρ) → f (M.substitute σ γ))
        (M.computation contracts)

    -- Types inhabit the next universe. They have formation and
    -- conversion of their own, without assuming Type : Type.
    module AsType (e : u ≡ type) where
      private valid = trans (cong hit (sym e)) (sym h)
      open S.TypeExpansion (as-type (r refl) valid) public using (formation; converts; as-code)

      after : ∀ {l} {Ω : K.Ctx l} (σ : K.Sub Ω Δ) (γ : M.Env Ω) →
        M.interpret (K._[_] formation σ) γ ≡ M.interpret (K._[_] (T z valid) σ) γ
      after σ γ = cong (λ f → f (M.substitute σ γ)) (M.conversion converts)

  module Rendered (v : Checked ν) (r : Render (value v)) where
    open Target (ty v) (value v) (classified v) r public

    -- Keep a large inference derivation out of the final semantic
    -- equality. The two smaller indices must agree with that derivation.
    module AtNormal (u z : Code) (p : ty v ≡ u) (q : value v ≡ z) =
      Target u z (trans (cong ν (sym q)) (trans (classified v) (cong hit p))) (λ e → r (trans q e))
