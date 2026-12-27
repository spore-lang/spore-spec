{-# OPTIONS --safe --cubical #-}

-- A uniform, internal classifier of spaces must itself remember
-- higher paths. The realization of a code can be completely arbitrary.
module Cubical.Presentation where

open import Foundation
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Container using (IsSet; pair-set; module SetRules)
open import Cubical.Identity using (Path; PathP; path-induction; transport)
open import Cubical.Erasure using (Empty)
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Glue using (identity; negation; distinct-loops; compute; via-id;
                                to-path; to-equiv; round-path; equiv-unique)
open import Agda.Builtin.Cubical.Glue using (_≃_; isEquiv)
open Bridge using (path-to-id; id-to-path; funext)
open SetRules model
open Functions model using (module Paths)

private
  variable
    i j k : Level
    A : Set i
    B : Set j
    F : A → Set j

  pair : ∀ {x y : A} {a : F x} {b : F y} (p : x ≡ y) →
         subst F p a ≡ b → _≡_ {A = Σ A F} (x , a) (y , b)
  pair refl refl = refl

  project : ∀ {x y : A} {a : F x} {b : F y} (p : x ≡ y)
            (q : subst F p a ≡ b) → cong fst (pair {F = F} p q) ≡ p
  project refl refl = refl

  cancel : ∀ {x y z : A} (p : x ≡ y) (q : y ≡ z) → trans (sym p) (trans p q) ≡ q
  cancel refl q = refl

  conjugate : ∀ {x y : A} (p : x ≡ y) (q : x ≡ x) →
              subst (λ z → z ≡ z) p q ≡ trans (sym p) (trans q p)
  conjugate refl q = unit q
    where
      unit : ∀ {i} {X : Set i} {a b : X} (p : a ≡ b) → p ≡ trans p refl
      unit refl = refl

  along : ∀ {x y : A} (p : Path x y) (a : F x) (b : F y) →
          subst F (path-to-id p) a ≡ b → PathP (λ r → F (p r)) a b
  along {F = F} {x} p a = path-induction
    (λ y q → (b : F y) → subst F (path-to-id q) a ≡ b → PathP (λ r → F (q r)) a b)
    (λ b h → id-to-path (trans (sym (cong (λ e → subst F e a)
                              (path-to-id (Bridge.round-id (refl {x = x}))))) h)) p

-- A small test space. Its loop is detected by the family of booleans
-- whose transport once around the circle is negation.
data Circle : Set where
  base : Circle
  loop : Path base base

private
  cover : Circle → Set
  cover base = Bool
  cover (loop r) = to-path negation r

  turn : base ≡ base
  turn = path-to-id loop

  nontrivial : refl ≡ turn → Empty
  nontrivial e = distinct-loops (λ r s → cover
    (subst (λ q → Path (id-to-path q) loop) (sym e) (Bridge.round-path loop) r s))

  spin : ∀ x → _≡_ {A = Circle} x x
  spin base = turn
  spin (loop r) = along {F = λ x → x ≡ x} loop turn turn
    (trans (conjugate turn turn) (cancel turn turn)) r

  Aut = Circle ≃ Circle
  unit = identity Circle
  look : Aut → Circle
  look e = fst e base

  -- A loop of self-equivalences, detected by evaluation at base.
  rotate = Paths.realize (id {A = Circle}) {g = id} spin
  proof = equiv-unique (subst isEquiv (fst rotate) (snd unit)) (snd unit)
  rotation : unit ≡ unit
  rotation = pair {F = isEquiv} (fst rotate) (path-to-id proof)

  detects : cong look rotation ≡ turn
  detects = trans (by-parts rotation)
    (trans (cong (cong (λ f → f base)) (project {F = isEquiv} (fst rotate) (path-to-id proof)))
           (snd rotate base))
    where
      by-parts : ∀ {e : Aut} (p : unit ≡ e) → cong look p ≡ cong (λ f → f base) (cong fst p)
      by-parts refl = refl

  inverse : ∀ {x y : A} (p : x ≡ y) → trans (sym p) p ≡ refl
  inverse refl = refl

  -- A factorization through a set would kill this loop even if
  -- the triangle only commuted up to a specified homotopy.
  cannot-factor : {S : Set i} → IsSet S → (f : Aut → S) (g : S → Circle) →
                  (∀ e → g (f e) ≡ look e) → Empty
  cannot-factor small f g h = nontrivial
    (trans (sym (inverse (h unit)))
      (trans (cong (restore {unit}) (small refl (cong f rotation))) (trans (triangle rotation) detects)))
    where
      restore : ∀ {e} → f unit ≡ f e → base ≡ look e
      restore {e} p = trans (sym (h unit)) (trans (cong g p) (h e))

      triangle : ∀ {e} (p : unit ≡ e) → restore {e} (cong f p) ≡ cong look p
      triangle refl = inverse (h unit)

  ua : Aut → Circle ≡ Circle
  ua e = path-to-id (to-path e)

  computes : ∀ e → subst (λ X → X) (ua e) base ≡ look e
  computes e = trans (agree (ua e))
    (trans (path-to-id (via-id (to-path e) base)) (path-to-id (compute e base)))
    where
      agree : ∀ {Y : Set} (p : Circle ≡ Y) →
              subst (λ X → X) p base ≡ transport (λ X → X) p base
      agree refl = refl

-- Even a split embedding, with no naturality or Kan axiom required
-- of the two maps, would be natural along paths by identity induction.
no-classifier : {Code : Set i} → (∀ c → IsSet (_≡_ {A = Code} c c)) →
                (code : Set → Code) (Realize : Code → Set j) →
                (write : ∀ X → X → Realize (code X)) (read : ∀ X → Realize (code X) → X) →
                (∀ X x → read X (write X x) ≡ x) → Empty
no-classifier one code Realize write read section =
  cannot-factor (one (code Circle)) (λ e → cong code (ua e))
    (λ p → read Circle (subst Realize p (write Circle base)))
    (λ e → trans (natural (ua e)) (computes e))
  where
    natural : ∀ {Y : Set} (p : Circle ≡ Y) →
              read Y (subst Realize (cong code p) (write Circle base)) ≡ subst (λ X → X) p base
    natural refl = section Circle base

open import Cartesian.Faces using (Dim; var; _·_)
open import Cartesian.Strings using (Base; Cells)
open import Cartesian.Higher using (Iso; iso; paths; encode; decode; back)

private
  from-iso : (e : Iso A B) → IsSet B → IsSet A
  from-iso e s {x} {y} p q = trans (sym (back d p))
    (trans (cong (decode d) (s (encode d p) (encode d q))) (back d q))
    where d = paths e x y

  -- Equality of two sets is equivalent to a set of equivalences.
  set-paths : {X Y : Set i} → IsSet Y → IsSet (X ≡ Y)
  set-paths {X = X} {Y} s = from-iso eq
    (pair-set (pi λ _ → s) λ _ → prop λ u v → path-to-id (equiv-unique u v))
    where
      eq : Iso (X ≡ Y) (X ≃ Y)
      eq = iso (to-equiv ∘ id-to-path) (path-to-id ∘ to-path)
        (λ p → trans (cong path-to-id (path-to-id (round-path (id-to-path p))))
                     (path-to-id (Bridge.round-id p)))
        (λ e → trans (cong to-equiv (path-to-id (Bridge.round-path (to-path e))))
                     (path-to-id (Cubical.Glue.round-equiv e)))

  function-paths : {f g : (x : A) → F x} → (∀ x → IsSet (f x ≡ g x)) → IsSet (f ≡ g)
  function-paths {f = f} {g} s = from-iso eq (pi s)
    where
      open Paths f
      eq : Iso (f ≡ g) (∀ x → f x ≡ g x)
      eq = iso point (λ h → fst (realize h))
        (λ p → unique _ p (snd (realize (point p)))) (λ h → funext (snd (realize h)))

  pair-paths : (x y : Σ A F) → IsSet (fst x ≡ fst y) → (∀ a → IsSet (F a)) → IsSet (x ≡ y)
  pair-paths {A = A} {F = F} x y s t = from-iso eq (pair-set s (λ _ → prop (t _)))
    where
      Parts = λ (z : Σ A F) → Σ (fst x ≡ fst z) λ p → subst F p (snd x) ≡ snd z

      split : ∀ {z} → x ≡ z → Parts z
      split refl = refl , refl

      join : ∀ {z} → Parts z → x ≡ z
      join (p , q) = pair {F = F} p q

      left : ∀ {z} (p : x ≡ z) → join {z} (split p) ≡ p
      left refl = refl

      right : ∀ {z} (p : Parts z) → split (join {z} p) ≡ p
      right (refl , refl) = refl

      eq : Iso (x ≡ y) (Parts y)
      eq = iso split (join {y}) left (right {y})

-- Compute the truncation of the actual record consumed by Resolve.
-- No truncation of the index category, or bound on cube size.
module Tables {i k} (C : Base i k) (j : Level) where
  open Base C renaming (unit to skip)
  open Cells
  private
    Values = Set → Point → Set j
    module Structure (T : Values) where
      Small = ∀ V x (a b : T V x) → (p q : a ≡ b) → p ≡ q
      Actions = (∀ V x y → Hom x y → T V x → T V y) ×
                (∀ V W x → (V → Dim W) → T V x → T W x)

      Laws : Actions → Set _
      Laws (f , g) =
        (∀ V x a → f V x x (skip x) a ≡ a) ×
        (∀ V x y z (u : Hom x y) (v : Hom y z) a →
           f V y z v (f V x y u a) ≡ f V x z (u ∙ v) a) ×
        (∀ V x a → g V V x var a ≡ a) ×
        (∀ V W Z x σ τ a → g W Z x τ (g V W x σ a) ≡ g V Z x (τ · σ) a) ×
        (∀ V W x y σ u a → g V W y σ (f V x y u a) ≡ f W x y u (g V W x σ a))

      Data = Small × Σ Actions Laws

      unique : ∀ (s t : Small) → s ≡ t
      unique s t = funext λ V → funext λ x → funext λ a → funext λ b →
                   funext λ p → funext λ q → prop (s V x a b) (s V x a b p q) (t V x a b p q)

      structure-set : IsSet Data
      structure-set = pair-set (prop unique) λ s →
        let value : ∀ V x → IsSet (T V x)
            value V x {a} {b} = s V x a b
            law : ∀ V x (a b : T V x) → IsSet (a ≡ b)
            law V x a b = prop (s V x a b)
        in pair-set (pair-set
            (pi λ V → pi λ x → pi λ y → pi λ u → pi λ a → value V y)
            (λ _ → pi λ V → pi λ W → pi λ x → pi λ σ → pi λ a → value W x))
          λ where
            (f , g) → pair-set (pi λ V → pi λ x → pi λ a → law V x _ _) λ _ →
              pair-set (pi λ V → pi λ x → pi λ y → pi λ z → pi λ u → pi λ v → pi λ a → law V z _ _) λ _ →
              pair-set (pi λ V → pi λ x → pi λ a → law V x _ _) λ _ →
              pair-set (pi λ V → pi λ W → pi λ Z → pi λ x → pi λ σ → pi λ τ → pi λ a → law Z x _ _)
                (λ _ → pi λ V → pi λ W → pi λ x → pi λ y → pi λ σ → pi λ u → pi λ a → law W y _ _)

    Table = Σ Values Structure.Data

    pack : Cells C j → Table
    pack c = Value c , (λ V x a b → small c V x {a} {b}) ,
      ((λ V x y → act c {V} {x} {y}) , (λ V W x → cube c {V} {W} {x})) ,
      (λ V x → unchanged c {V} {x}) , (λ V x y z → twice c {V} {x} {y} {z}) ,
      (λ V x → constant c {V} {x}) , (λ V W Z x → substitute c {V} {W} {Z} {x}) ,
      (λ V W x y → natural c {V} {W} {x} {y})

    unpack : Table → Cells C j
    unpack (T , s , (f , g) , u , v , w , k′ , l) = record
      { Value = T
      ; small = λ V x {a} {b} → s V x a b
      ; act = λ {V} {x} {y} → f V x y
      ; cube = λ {V} {W} {x} → g V W x
      ; unchanged = λ {V} {x} → u V x
      ; twice = λ {V} {x} {y} {z} → v V x y z
      ; constant = λ {V} {x} → w V x
      ; substitute = λ {V} {W} {Z} {x} → k′ V W Z x
      ; natural = λ {V} {W} {x} {y} → l V W x y
      }

    table-paths : (c d : Table) → IsSet (c ≡ d)
    table-paths c d = pair-paths c d
      (function-paths λ V → function-paths λ x → set-paths (λ {a b} → fst (snd d) V x a b))
      Structure.structure-set

  one : (c d : Cells C j) → IsSet (c ≡ d)
  one c d = from-iso (paths (iso pack unpack (λ _ → refl) (λ _ → refl)) c d)
                     (table-paths (pack c) (pack d))

  impossible : ∀ {l} (code : Set → Cells C j) (Realize : Cells C j → Set l) →
               (write : ∀ X → X → Realize (code X)) (read : ∀ X → Realize (code X) → X) →
               (∀ X x → read X (write X x) ≡ x) → Empty
  impossible = no-classifier (λ c → one c c)

  -- Decorating a table by any set of further choices (e.g. a
  -- collection of set-valued operations with propositional laws)
  -- still cannot supply the missing path.
  equipped : ∀ {l m} (Extra : Cells C j → Set l) → (∀ c → IsSet (Extra c)) →
             (code : Set → Σ (Cells C j) Extra) (Realize : Σ (Cells C j) Extra → Set m) →
             (write : ∀ X → X → Realize (code X)) (read : ∀ X → Realize (code X) → X) →
             (∀ X x → read X (write X x) ≡ x) → Empty
  equipped Extra s = no-classifier λ c → pair-paths c c (one (fst c) (fst c)) s
