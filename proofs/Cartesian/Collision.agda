{-# OPTIONS --safe --without-K #-}

-- Two arguments have a common restriction. An extensional product in
-- the sense of Kripke.Product would select a path across this collision
-- from the *values alone*, uniformly in the type Y.
module Cartesian.Collision where

open import Foundation
open import Cartesian.Container using (IsSet; discrete)
open import Cartesian.Dependent using (push)
open import Cartesian.Faces using (end; var; diagonal)
open import Cartesian.Filling using (Box)
open Box
open import Cartesian.Guarded using (Cut; cut; module Model)
open import Cartesian.Kripke using (Product; Operation; run; runs)
open import Cartesian.Reversible using (Reversible; inverse; contract)
open import Cartesian.RuntimeArrow using (module Runtime)
open import Cartesian.Square using (module Programs)
open import Cartesian.Transition
open import Cartesian.Uniform
open import PathRules using (Rules)
open import Task.Tree using (∅; Command)

Args : Bool → Set
Args false = Bool
Args true = ⊤

domain : Diagram lzero
domain = diagram Args (λ _ → tt)

A = line domain at-zero

merged : World ⊤
merged = world ⊤ (λ _ → end false)

collision : generic ⇒ merged
collision = to merged

irreversible : ¬ Reversible A
irreversible e = impossible (cong fst (trans (contract h tt (false , refl))
                                            (sym (contract h tt (true , refl)))))
  where
    h = e collision {end false} refl
    impossible : false ≡ true → ⊥
    impossible ()

-- Both old values are tokens. Their restrictions are respectively Y
-- and Bool, in the same universe-valued fibre at the new argument.
Result : ∀ a → Args a → Set₁
Result false _ = Cut
Result true _ = Set

select : Set → Bool → Set
select Y false = Y
select Y true = Bool

values : Set → Payload domain (lsuc lzero)
values Y = payload Result (λ x _ → select Y x)

empty : IsSet (Command ∅)
empty {()} p q

module Test (R : Rules) (Y : Set) where
  open Model R ∅ empty
  B = family (values Y) at-zero
  module T = Runtime R ∅ empty B

  -- Exercise the full inputs of the positive theorem.
  module F = Pure R at-zero (values Y)
  module Reindex {X} (δ : ⊤ → Cartesian.Faces.Dim X) = PullPure R at-zero (values Y) δ

  private
    label : ∀ a x → Result a x
    label false _ = cut
    label true _ = Bool

    moved : (p : Y ≡ Bool) → ∀ {a b} (s : a ≤ b) x →
            route (values Y) s {x} refl (label a x) ≡ label b (act domain s x)
    moved p {false} {false} _ x = refl
    moved p {false} {true} _ false = p
    moved p {false} {true} _ true = refl
    moved p {true} {false} ()
    moved p {true} {true} _ x = refl

    transfer : (p : Y ≡ Bool) → ∀ {a b} (s : a ≤ b) {x y} (e : act domain s x ≡ y) →
               route (values Y) s e (label a x) ≡ label b y
    transfer p s {x} refl = moved p s x

    emit : ∀ w t x → T.Trace w t x
    T.observe (emit w t x) zero = cut
    T.observe (emit w t x) (suc n) = done , λ _ → label (state at-zero w) x
    T.truncate (emit w t x) zero = refl
    T.truncate (emit w t x) (suc n) = refl

  program : Y ≡ Bool → Operation T.computation
  run (program p) = emit
  runs (program p) f e d = T.Equality.ext λ where
    zero → refl
    (suc _) → cong (λ v → done , λ _ → v) (transfer p (advance at-zero f) d)

  module C = Programs R ∅ empty (values Y)
  module E = C.Arrow
  module Whole = E.Over at-zero

  code : Y ≡ Bool → E.Cone
  E.old (code p) = run (program p) generic (end false)
  E.new (code p) = run (program p) merged (end false)
  E.commutes (code p) x = runs (program p) collision {end false} refl {x} refl

  -- The two local functions agree definitionally for ALL witnesses.
  pointwise : ∀ p q → (E.old (code p) ≡ E.old (code q)) × (E.new (code p) ≡ E.new (code q))
  pointwise p q = refl , refl

  -- Supply a genuine function box and specialize the ambient
  -- coordinate to zero. The comparison remains visible before the
  -- transition, while the new application agrees after it.
  module Example where
    module L = C.Local at-zero
    φ = diagonal (var tt) (end false)
    δ : ⊤ → Cartesian.Faces.Dim ⊤
    δ _ = end false

    module Q = Whole.Reindex δ

    section : Y ≡ Bool → ∀ w t → El Whole.object w t
    section p w t = act E.functions {false} {state at-zero w} (advance at-zero (to w)) (code p)

    compatible : ∀ p {w v} (f : w ⇒ v) t u →
      act E.functions {state at-zero w} {state at-zero v} (advance at-zero f) (section p w t) ≡ section p v u
    compatible p {w} {v} f t u =
      compose E.functions {false} {state at-zero w} {state at-zero v}
        (advance at-zero (to w)) (advance at-zero f) (advance at-zero (to v)) (code p)

    input : Y ≡ Bool → Tube Whole.object (end false) φ
    cap (box (input p) w) = section p w (end false)
    wall (box (input p) w) t h = section p w t
    attach (box (input p) w) h = refl
    agree (box (input p) w) t h k = refl
    base-res (input p) f = compatible p f (end false) (end false)
    wall-res (input p) f {t} {u} e h k = compatible p f t u

    solution : ∀ p → Filler (input p)
    solution p = Whole.whole (input p)

    retained : ∀ p → fill (solution p) generic (end true) ≡ code p
    retained p = refl

    same-answers : ∀ p q w t x →
      L.apply-at w t (fill (solution p) w t) x ≡ L.apply-at w t (fill (solution q) w t) x
    same-answers p q w t x = cong (L.to-local w t x)
      (same-at (state at-zero w) (advance at-zero (to w)) x)
      where
        same-at : ∀ b (s : false ≤ b) y →
          E.call b (act E.functions {false} {b} s (code p)) y ≡ E.call b (act E.functions {false} {b} s (code q)) y
        same-at false s y = refl
        same-at true s y = refl

    same-after : ∀ p q t → fill (solution p) (pull δ generic) t ≡ fill (solution q) (pull δ generic) t
    same-after p q t = refl

    absent : ¬ Side φ generic
    absent ()

    active : Side (Cartesian.Faces.restrict δ φ) generic
    active = refl

    after : ∀ p t → fill (solution p) (pull δ generic) t ≡
                    wall (box (Q.Q.tube (input p)) generic) t active
    after p t = trans (Q.substitute (input p) generic t)
                      (on-wall (Q.new-fill (Q.Q.tube (input p))) generic t active)

  -- A cone contains precisely the comparisons needed to recover
  -- the path when both old applications have returned.
  private
    head : ∀ x → T.Trace generic (end false) x → Head
    head x z = fst (T.observe z 1)

    Ready : E.Cone → Set
    Ready a = ∀ x → head x (E.old a x) ≡ done

    read : T.View 1 merged (end false) tt → Set
    read (done , f) = f tt
    read (delay , _) = Bool
    read (request () , _)

    image : ∀ x (z : T.Trace generic (end false) x) → head x z ≡ done →
            read (T.observe (push T.computation collision {end false} refl {x} refl z) 1)
            ≡ select Y x
    image x z d with T.observe z 1
    ... | done , f = refl
    ... | delay , _ = abort (different d)
      where
        different : delay ≡ done → ⊥
        different ()
    ... | request () , _

    -- Read the *same* new application along each of the two old
    -- arguments. Only the head at depth one is needed.
    extract : ∀ a → Ready a → Y ≡ Bool
    extract a h = trans (both false) (sym (both true))
      where
        new = E.new a tt
        both : ∀ x → select Y x ≡ read (T.observe new 1)
        both x = trans (sym (image x (E.old a x) (h x)))
          (cong (λ z → read (T.observe z 1)) (E.commutes a x))

    congruent : ∀ {a b} → a ≡ b → (h : Ready a) (k : Ready b) → extract a h ≡ extract b k
    congruent {a} refl h k = cong (extract a) (PathRules.Derived.funext R λ x →
      discrete node (h x) (k x))

  recover : Y ≡ Bool → Y ≡ Bool
  recover p = extract (code p) (λ _ → refl)

  reflect : ∀ {p q} → code p ≡ code q → recover p ≡ recover q
  reflect e = congruent e (λ _ → refl) (λ _ → refl)

  module Forced {k} (P : Product T.computation k) where
    open Product P
    private
      restrict : El obj generic (end false) → E.Cone
      E.old (restrict a) = call generic (end false) a
      E.new (restrict a) = call merged (end false) (res obj collision {end false} refl a)
      E.commutes (restrict a) x = commutes collision {end false} refl a {x} refl

      pack : Y ≡ Bool → E.Cone
      pack p = restrict (abstract-op (program p) generic (end false))

      ready : ∀ p → Ready (pack p)
      ready p x = cong (head x) (current (program p) generic (end false) x)

      same-code : ∀ p q → pack p ≡ pack q
      same-code p q = cong restrict (separate λ f e x →
        trans (beta (program p) f e x) (sym (beta (program q) f e x)))

    pick : Y ≡ Bool → Y ≡ Bool
    pick p = extract (pack p) (ready p)
    independent : ∀ p q → pick p ≡ pick q
    independent p q = congruent (same-code p q) (ready p) (ready q)

-- Normalize any uniform endomap of the based path space. Path
-- induction gives a left inverse without assuming a computation rule.
private
  module Normalize (f : ∀ Y → Y ≡ Bool → Y ≡ Bool) where
    computes : ∀ Y (p : Y ≡ Bool) → trans (f Y p) (sym (f Bool refl)) ≡ p
    computes .Bool refl = cancel (f Bool refl)
      where
        cancel : ∀ {i} {A : Set i} {x y : A} (e : x ≡ y) → trans e (sym e) ≡ refl
        cancel refl = refl

    injective : ∀ Y (p q : Y ≡ Bool) → f Y p ≡ f Y q → p ≡ q
    injective Y p q e = trans (sym (computes Y p))
      (trans (cong (λ d → trans d (sym (f Bool refl))) e) (computes Y q))

faithful : ∀ R Y (p q : Y ≡ Bool) → Test.code R Y p ≡ Test.code R Y q → p ≡ q
faithful R Y p q e = Normalize.injective (Test.recover R) Y p q (Test.reflect R Y {p} {q} e)

module Obstruction (R : Rules) {k : Set → Level}
                   (products : ∀ Y → Product (Test.T.computation R Y) (k Y)) where
  module F (Y : Set) = Test.Forced R Y (products Y)

  collapse : (p : Bool ≡ Bool) → refl ≡ p
  collapse p = Normalize.injective F.pick Bool refl p (F.independent Bool refl p)
