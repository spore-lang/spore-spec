{-# OPTIONS --safe --without-K #-}

-- A fixed discrete branching shape, with possibly higher-dimensional
-- values at its positions. No discreteness assumption on values.
module Cartesian.Container where

open import Foundation
open import Cartesian.Faces using (Dim; Cof; var; bound; act-dim; restrict)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Coherence using (Lifts; module Sum; module Functions)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    i j : Level
    X : Set

IsSet : Set i → Set i
IsSet S = ∀ {a b : S} (p q : a ≡ b) → p ≡ q

-- Paths starting at one particular point can be unique even
-- when the rest of the type carries higher paths.
SetAt : {S : Set i} → S → Set i
SetAt {S = S} a = ∀ {b : S} (p q : a ≡ b) → p ≡ q

-- Reuse uniqueness on the right end of a matching comparison.
ending : ∀ {A : Set i} {a b : A} → SetAt b → (p q : a ≡ b) → p ≡ q
ending s refl q = s refl q

pair-at : ∀ {A : Set i} {B : A → Set j} {a : A} {b : B a} →
          SetAt a → SetAt b → SetAt {S = Σ A B} (a , b)
pair-at {A = A} {B} {a} {b} base fibre refl q = recover q
  where
    combine : ∀ {a′ b′} (e : a ≡ a′) → subst B e b ≡ b′ → (a , b) ≡ (a′ , b′)
    combine refl refl = refl

    split : ∀ {x} (p : (a , b) ≡ x) →
            Σ (a ≡ fst x) λ e → Σ (subst B e b ≡ snd x) λ u →
            combine e u ≡ p
    split refl = refl , refl , refl

    recover : (p : (a , b) ≡ (a , b)) → refl ≡ p
    recover p with split p
    ... | e , u , r with base e refl
    ... | refl with fibre u refl
    ... | refl = r

pair-set : ∀ {A : Set i} {B : A → Set j} → IsSet A → (∀ a → IsSet (B a)) → IsSet (Σ A B)
pair-set base fibre {a = a , b} = pair-at base (fibre a)

module SetRules (R : Rules) where
  open Functions R using (module Paths)

  pi-at : ∀ {i j} {A : Set i} {B : A → Set j} {f : (x : A) → B x} →
          (∀ a → SetAt (f a)) → SetAt f
  pi-at {f = f} s p q = Paths.unique f p q λ x → s x _ _

  pi : ∀ {i j} {A : Set i} {B : A → Set j} →
       (∀ a → IsSet (B a)) → IsSet ((a : A) → B a)
  pi s {a} = pi-at (λ x → s x)

  prop : ∀ {i} {A : Set i} → (∀ x y → _≡_ {A = A} x y) → IsSet A
  prop h {a} refl q = trans (sym (norm refl)) (norm q)
    where
      cancel : ∀ {i} {A : Set i} {x y : A} (p : x ≡ y) → trans (sym p) p ≡ refl
      cancel refl = refl
      norm : ∀ {b} (p : a ≡ b) → trans (sym (h a a)) (h a b) ≡ p
      norm refl = cancel (h a a)

record Container : Set₁ where
  constructor container
  field
    Shape : Set
    Pos : Shape → Set
    discrete : IsSet Shape
open Container public

module Lift (C : Container) where
  Value : (Shape C → Set i) → Set i
  Value Y = Σ (Shape C) λ s → Pos C s → Y s

  private
    variable
      A : Shape C → Line X i

  values : (Shape C → Line X i) → Line X i
  El (values A) w t = Value (λ s → El (A s) w t)
  res (values A) f e (s , g) = s , res (A s) f e ∘ g

  laws : (R : Rules) → (∀ s → Laws (A s)) → Laws (values A)
  unit (laws R l) w t (s , k) = cong (s ,_) (Derived.funext R λ p → unit (l s) w t (k p))
  comp (laws R l) f g p q (s , k) = cong (s ,_) (Derived.funext R λ a → comp (l s) f g p q (k a))

  private
    variable
      Y : Shape C → Set i
      s : Shape C

  read : (a : Value Y) → fst a ≡ s → Pos C s → Y s
  read (_ , k) refl = k

  -- Different proofs of membership in a face need not agree. Only the
  -- identification of the discrete shapes is proof independent.
  read-map : ∀ {Y : Shape C → Set i} {Z : Shape C → Set j} (h : ∀ s → Y s → Z s) (a : Value Y) (b : Value Z) →
             (fst a , h (fst a) ∘ snd a) ≡ b → (e : fst a ≡ s) (d : fst b ≡ s) →
             ∀ p → h s (read a e p) ≡ read b d p
  read-map h a ._ refl e d p with discrete C e d
  ... | refl with e
  ... | refl = refl

  assemble : (R : Rules) (k : Pos C s → Y s) (a : Value Y) (e : fst a ≡ s) →
             (∀ p → k p ≡ read a e p) → (s , k) ≡ a
  assemble R k (_ , g) refl h = cong (_ ,_) (Derived.funext R h)

  module Split {X : Set} {i} {A : Shape C → Line X i} {r : Dim X} {φ : Cof X}
               (b : Tube (values A) r φ) {shape : Shape C}
               (anchor : fst (cap (box b generic)) ≡ shape) where

    at-cap : ∀ w → fst (cap (box b w)) ≡ shape
    at-cap w = trans (sym (cong fst (base-res b (to w)))) anchor

    -- A single fresh wall specializes to the source and to the requested
    -- coordinate. This forces the head to match the cap on any active face.
    at-wall : ∀ w t p → fst (wall (box b w) t p) ≡ shape
    at-wall w t p = trans (sym (each t)) (trans (each (start r w))
                        (trans (cong fst (attach (box b w) p)) (at-cap w)))
      where
        each : ∀ z → fst (wall (box b (fresh w)) (var (bound tt)) (extend φ w p)) ≡
                     fst (wall (box b w) z p)
        each z = cong fst (wall-res b (use z) {var (bound tt)} refl (extend φ w p) p)

    leaf : Pos C shape → Tube (A shape) r φ
    cap (box (leaf p) w) = read (cap (box b w)) (at-cap w) p
    wall (box (leaf p) w) t h = read (wall (box b w) t h) (at-wall w t h) p
    attach (box (leaf p) w) h =
      read-map (λ _ → id) _ _ (attach (box b w) h) (at-wall w _ h) (at-cap w) p
    agree (box (leaf p) w) t h k =
      read-map (λ _ → id) _ _ (agree (box b w) t h k) (at-wall w t h) (at-wall w t k) p
    base-res (leaf p) {w} {v} f =
      read-map (λ s → res (A s) f (at-source f r)) _ _ (base-res b f) (at-cap w) (at-cap v) p
    wall-res (leaf p) {w} {v} f {t} {u} e h k =
      read-map (λ s → res (A s) f e) _ _ (wall-res b f e h k) (at-wall w t h) (at-wall v u k) p

    build : (R : Rules) → Kan (A shape) → Filler b
    fill (build R K) w t = shape , λ p → fill (K (leaf p)) w t
    same (build R K) w = assemble R _ _ (at-cap w) (λ p → same (K (leaf p)) w)
    on-wall (build R K) w t h = assemble R _ _ (at-wall w t h) (λ p → on-wall (K (leaf p)) w t h)
    natural (build R K) f e = cong (_ ,_) (Derived.funext R λ p → natural (K (leaf p)) f e)

  kan : (R : Rules) → (∀ s → Kan (A s)) → Kan (values A)
  kan {A = A} R K b = Split.build {A = A} b refl R (K _)

  module Map {X Y i j} {d : Index X Y} {A : Shape C → Line X i} {B : Shape C → Line Y j}
             (f : ∀ s → Change d (A s) (B s)) where
    action : Change d (values A) (values B)
    apply action w e (s , k) = s , apply (f s) w e ∘ k

    -- The discrete head contributes no loop. Lift the remaining
    -- function path independently at every response, including none.
    lift : (R : Rules) → ∀ w {t u} (e : link d w t u) →
           (∀ s → Lifts (apply (f s) w e)) → Lifts (apply action w e)
    lift R w {t} {u} e h =
      Sum.lift (discrete C)
        {Y = λ s → Pos C s → El (A s) (back d w) t}
        {Z = λ s → Pos C s → El (B s) w u}
        (λ s k → apply (f s) w e ∘ k)
        (λ s → Functions.branches R {f = apply (f s) w e} (h s))

    module Compare {r φ} {b : Tube (values A) r φ}
                   {c : Tube (values B) (coord d r) (extent d φ)} (m : Matches action b c) where
      shape = fst (cap (box b generic))
      module U = Split {A = A} b refl

      align : fst (cap (box c generic)) ≡ shape
      align = trans (sym (cong fst (caps m generic))) (U.at-cap (back d generic))
      module V = Split {A = B} c align

      leaves : (k : Pos C shape) → Matches (f shape) (U.leaf k) (V.leaf k)
      caps (leaves k) w = read-map (λ s → apply (f s) w (source d r w)) _ _ (caps m w)
                                   (U.at-cap (back d w)) (V.at-cap w) k
      walls (leaves k) w {t} {u} e p q =
        read-map (λ s → apply (f s) w e) _ _ (walls m w e p q)
                 (U.at-wall (back d w) t p) (V.at-wall w u q) k

      anchored : (R : Rules) (L : ∀ s → Kan (B s)) {s : Shape C}
                 (e : fst (cap (box c generic)) ≡ s) →
                 Split.build {A = B} c e R (L s) ≡ kan {A = B} R L c
      anchored R L refl = refl

    preserves : (R : Rules) {K : ∀ s → Kan (A s)} {L : ∀ s → Kan (B s)} →
                (∀ s → Preserves (f s) (K s) (L s)) →
                Preserves action (kan {A = A} R K) (kan {A = B} R L)
    preserves R {K} {L} law {b = b} {c} m w {u = u} e =
      trans (cong (shape ,_) (Derived.funext R λ k → law shape (leaves k) w e))
            (cong (λ a → fill a w u) (anchored R L align))
      where open Compare m

  square : {B : Shape C → Line X j} {F : Shape C → Line X i}
           (R : Rules) (d : ∀ s → Change fixed (F s) (B s)) → (∀ s → Square (d s)) →
           Square (Map.action d)
  square R d sq f e (s , k) = cong (s ,_) (Derived.funext R λ p → sq s f e (k p))

  -- For a dimension substitution, the induced change is transport in
  -- the whole value. Prove it by path induction on the coordinate.
  module Substitute {X Y i} {A : Shape C → Line X i} (δ : X → Dim Y) where
    module M = Map (λ s → restriction δ (A s))

    private
      cast-value : ∀ w {t u} (e : t ≡ u) (a : El (values A) (pull δ w) t) →
                   apply M.action w e a ≡ apply (restriction δ (values A)) w e a
      cast-value w refl a = refl

      compare : ∀ {r φ} {b : Tube (values A) r φ}
                {c : Tube (reindex δ (values A)) (act-dim δ r) (restrict δ φ)} →
                Matches (restriction δ (values A)) b c → Matches M.action b c
      caps (compare {r} m) w = trans (cast-value w (source (sub δ) r w) _) (caps m w)
      walls (compare m) w e p q = trans (cast-value w e _) (walls m w e p q)

    stable : (R : Rules) {K : ∀ s → Kan (A s)} {H : ∀ s → Kan (reindex δ (A s))} →
             (∀ s → Preserves (restriction δ (A s)) (K s) (H s)) →
             Preserves (restriction δ (values A)) (kan {A = A} R K)
                       (kan {A = λ s → reindex δ (A s)} R H)
    stable R {K} {H} law m w e = trans (sym (cast-value w e _))
      (M.preserves R {K} {H} law (compare m) w e)
