{-# OPTIONS --safe --without-K #-}

-- Control may inspect or replace the discrete shape of the whole
-- machine. Every live value in the successor has a source position.
-- Following the back map duplicates, moves or discards captured values
-- without inspecting a higher-dimensional payload.
module Cartesian.Execution where

open import Foundation
open import Cartesian.Container
import Cartesian.Faces
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform hiding (base)
open import Cartesian.Guarded using (module Model; cut)
open import Cartesian.GuardedLimit using (module Constant)
open import Task.Tree using (∅)
open import PathRules using (Rules; module Derived)
open Box

data Step (D : Container) (s : Shape D) : Set where
  halt : Step D s
  tick : (next : Shape D) → (Pos D next → Pos D s) → Step D s

Program : Container → Set
Program D = ∀ s → Step D s

private
  void : IsSet ⊥
  void {()} p q

-- Compare with a tube whose common shape is known only up to a
-- path. Only shape equality is proof independent.
private
  module Focus (R : Rules) {D : Container} {X i} (F : Shape D → Line X i)
               (K : ∀ s → Kan (F s)) {r φ} (b : Tube (Lift.values D F) r φ) where
    open Lift D

    lookup : ∀ {s w t} {k : Pos D s → El (F s) w t} {a : El (values F) w t} →
             (s , k) ≡ a → (e : fst a ≡ s) → ∀ p → k p ≡ read a e p
    lookup refl e p with discrete D e refl
    ... | refl = refl

    assemble-at : ∀ {s} (a : fst (cap (box b generic)) ≡ s) w t (k : Pos D s → El (F s) w t) →
                  (∀ p → k p ≡ fill (K s (Split.leaf {A = F} b a p)) w t) →
                  (s , k) ≡ fill (kan {A = F} R K b) w t
    assemble-at refl w t k h = cong (_ ,_) (Derived.funext R h)

    module Pin (s : Shape D) (a : fst (cap (box b generic)) ≡ s) where
      open Split {A = F} b a public using (leaf; at-cap; at-wall)

      at-base : ∀ w {k : Pos D s → El (F s) w (start r w)} →
                (s , k) ≡ cap (box b w) → ∀ p → k p ≡ cap (box (leaf p) w)
      at-base w e = lookup e (at-cap w)

      at-side : ∀ w t p {k : Pos D s → El (F s) w t} →
                (s , k) ≡ wall (box b w) t p → ∀ j → k j ≡ wall (box (leaf j) w) t p
      at-side w t p e = lookup e (at-wall w t p)

      join = assemble-at a

-- Evaluate into the existing guarded computation object. A return
-- exposes the complete final state, including the remaining store.
module Run (R : Rules) (D : Container) (step : Program D) {X i} (A : Line X i) where
  module State = Lift D
  module Tree = Model R ∅ void
  open Tree
  data-at : Shape D → Line X i
  data-at _ = A

  states : Line X i
  states = State.values data-at

  module P = Constant R ∅ void states
  module T = P.C.T
  open T.Cone

  view : ℕ → Line X i
  view n = Stage n (λ _ → states)

  eval : ∀ n {w t} (s : Shape D) → (Pos D s → El A w t) → El (view n) w t
  eval zero s k = cut
  eval (suc n) s k with step s
  ... | halt = done , λ _ → s , k
  ... | tick d f = delay , λ _ → eval n d (k ∘ f)

  forget : ∀ n {w t} s (k : Pos D s → El A w t) →
           apply (T.drop n) w {t} refl (eval (suc n) s k) ≡ eval n s k
  forget zero s k = refl
  forget (suc n) s k with step s
  ... | halt = refl
  ... | tick d f = cong (λ z → delay , λ _ → z) (forget n d (k ∘ f))

  run : ∀ {w t} → El states w t → El P.C.all w t
  observe (run (s , k)) n = eval n s k
  truncate (run (s , k)) n = forget n s k

  module Value = Constant R ∅ void A
  module Fill (K : Kan A) (stable : Preserves Value.forget K K) where
    state-kan : Kan states
    state-kan = State.kan {A = data-at} R (λ _ → K)

    private
      module M = State.Map {A = data-at} {B = data-at} (λ _ → Value.forget)

      match : ∀ {r φ} {b c : Tube states r φ} → Matches P.forget b c → Matches M.action b c
      caps (match m) w = caps m w
      walls (match m) w refl p q = walls m w refl p q

    state-stable : Preserves P.forget state-kan state-kan
    state-stable m w refl = M.preserves R {K = λ _ → K} {L = λ _ → K}
                                        (λ _ → stable) (match m) w refl

    module Full = P.Fill state-kan state-stable

    run-kan : Kan P.C.all
    run-kan = Full.kan

    stage : ∀ n → Kan (view n)
    stage = stage-kan {A = λ _ → states} (λ _ → state-kan)

    -- An arbitrary compatible input for every captured position.
    -- The target tube can be built independently. No equality of its
    -- boundary proofs with the proofs on the input is needed.
    module Compare {r φ} where
      Fields : Shape D → Set (lsuc i)
      Fields s = Pos D s → Tube A r φ

      base : ∀ {s} → Fields s → ∀ w → Pos D s → El A w (start r w)
      base h w j = cap (box (h j) w)
      side : ∀ {s} → Fields s → ∀ w t → Side φ w → Pos D s → El A w t
      side h w t p j = wall (box (h j) w) t p
      filled : ∀ {s} → Fields s → ∀ w t → Pos D s → El A w t
      filled h w t j = fill (K (h j)) w t

      terminal : ∀ s (h : Fields s) (b : Tube states r φ) →
                 (∀ w → (s , base h w) ≡ cap (box b w)) →
                 (∀ w t p → (s , side h w t p) ≡ wall (box b w) t p) →
                 ∀ w t → (s , filled h w t) ≡ fill (state-kan b) w t
      terminal s h b f g w t = Q.join w t _ λ j → stable (related j) w refl
        where
          module Q = Focus.Pin R {D = D} data-at (λ _ → K) b s (cong fst (sym (f generic)))
          related : ∀ j → Matches Value.forget (h j) (Q.leaf j)
          caps (related j) v = Q.at-base v (f v) j
          walls (related j) v {u} refl p q =
            trans (Q.at-side v u p (g v u p) j) (agree (box (Q.leaf j) v) u p q)

      module NodeAt (n : ℕ) (b : Tube (view (suc n)) r φ) =
        Focus R {D = node} (choose states (view n)) (branches state-kan (stage n)) b

      commute : ∀ n s (h : Fields s) (b : Tube (view n) r φ) →
                (∀ w → eval n s (base h w) ≡ cap (box b w)) →
                (∀ w t p → eval n s (side h w t p) ≡ wall (box b w) t p) →
                ∀ w t → eval n s (filled h w t) ≡ fill (stage n b) w t
      commute zero s h b f g w t = refl
      commute (suc n) s h b f g w t with step s
      ... | halt = Q.join w t _ λ j → terminal s h (Q.leaf j)
          (λ v → Q.at-base v (f v) j) (λ v u p → Q.at-side v u p (g v u p) j) w t
        where module Q = NodeAt.Pin n b done (cong fst (sym (f generic)))
      ... | tick d route = Q.join w t _ λ j → commute n d (h ∘ route) (Q.leaf j)
          (λ v → Q.at-base v (f v) j) (λ v u p → Q.at-side v u p (g v u p) j) w t
        where module Q = NodeAt.Pin n b delay (cong fst (sym (f generic)))

    execute : Change fixed states P.C.all
    apply execute w refl x = run x

    private
      restrict-eval : ∀ n {w v} (f : w ⇒ v) {t u} (e : Cartesian.Faces.act-dim (ren f) t ≡ u)
                      (s : Shape D) (k : Pos D s → El A w t) →
                      eval n s (res A f e ∘ k) ≡ res (view n) f e (eval n s k)
      restrict-eval zero f e s k = refl
      restrict-eval (suc n) f e s k with step s
      ... | halt = refl
      ... | tick d route = cong (λ z → delay , λ _ → z) (restrict-eval n f e d (k ∘ route))

    square : Square execute
    square f e (s , k) = Full.ext λ n → restrict-eval n f e s k

    -- The same statement at all depths, including the equality of the
    -- truncation witnesses. In particular this covers non-termination.
    preserves : Preserves execute state-kan run-kan
    preserves {b = b} {c} m w {t} refl = Full.ext λ n →
      Compare.commute n s B.leaf (Full.Diagram.stage c n)
        (λ v → align n (cap (box b v)) (B.at-cap v) (caps m v))
        (λ v u p → align n (wall (box b v) u p) (B.at-wall v u p) (walls m v refl p p))
        w t
      where
        s = fst (cap (box b generic))
        module B = State.Split {A = data-at} b refl

        align : ∀ n {v u} (x : El states v u) (a : fst x ≡ s)
                {y : El P.C.all v u} → run x ≡ y →
                eval n s (State.read x a) ≡ observe y n
        align n (._ , k) refl refl = refl

    -- Apply the interpreter to every boundary value independently.
    boundary : ∀ {r φ} → Tube states r φ → Tube P.C.all r φ
    cap (box (boundary b) w) = run (cap (box b w))
    wall (box (boundary b) w) t p = run (wall (box b w) t p)
    attach (box (boundary b) w) p = cong run (attach (box b w) p)
    agree (box (boundary b) w) t p q = cong run (agree (box b w) t p q)
    base-res (boundary {r} b) {w} f =
      trans (sym (square f (at-source f r) (cap (box b w)))) (cong run (base-res b f))
    wall-res (boundary b) {w} f {t} e p q =
      trans (sym (square f e (wall (box b w) t p))) (cong run (wall-res b f e p q))

    private
      matches : ∀ {r φ} (b : Tube states r φ) → Matches execute b (boundary b)
      caps (matches b) w = refl
      walls (matches b) w {t} refl p q = cong run (agree (box b w) t p q)

    commute : ∀ {r φ} (b : Tube states r φ) w t →
              run (fill (state-kan b) w t) ≡ fill (run-kan (boundary b)) w t
    commute b w t = preserves (matches b) w refl

    laws : Laws A → Laws P.C.all
    laws l = Full.laws (λ _ → State.laws {A = data-at} R (λ _ → l))

    module Reindex {Y} (δ : X → Cartesian.Faces.Dim Y) (H : Kan (reindex δ A))
                   (compatible : Preserves (restriction δ A) K H) where
      restricted : Kan (reindex δ states)
      restricted = State.kan {A = λ _ → reindex δ A} R (λ _ → H)

      stable-state : Preserves (restriction δ states) state-kan restricted
      stable-state = State.Substitute.stable {A = data-at} δ R
        {K = λ _ → K} {H = λ _ → H} (λ _ → compatible)

      -- Independently recompute both sides, including walls that become
      -- active only after identifying two previously independent names.
      module Again {r φ} (b : Tube states r φ) w t where
        module Out = Full.Restrict δ (λ _ → restricted) (λ _ → stable-state) (boundary b) w t

        after : run (fill (restricted (Pull.tube δ b)) w t) ≡ Out.again
        after = trans (cong run (sym (stable-state (Pull.matches δ b) w refl)))
                      (trans (commute b (pull δ w) t) Out.substitute)
