{-# OPTIONS --safe --without-K #-}

-- What extra evidence is needed if the sequence itself is treated as
-- an Agda record in one fibre? This is stronger than the guarded model,
-- whose equalities are indexed by observation depth.
module Cartesian.GuardedLimit where

open import Foundation
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)
open import Cartesian.Faces using (Dim)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Coherence using (Lifts; module Tower; identity-lifts)
open import Cartesian.Container using (IsSet)
open import Cartesian.Guarded using (Cut; module Model)
open Box

module Limit (R : Rules) (S : Signature) (commands : IsSet (Command S))
             {X i} {A : ℕ → Line X i} (down : ∀ n → Change fixed (A (suc n)) (A n))
             (sq : ∀ n → Square (down n)) where
  open Model R S commands
  module T = Time down
  open T.Cone

  all : Line X i
  El all = T.Cone
  res all = T.restrict-cone sq

  -- The paths in the second field need not be propositions.
  module Equality {w : World X} {t : Coord w} where
    Compatible : (∀ n → El (Stage n A) w t) → Set i
    Compatible x = ∀ n → apply (T.drop n) w refl (x (suc n)) ≡ x n

    required : {x y : T.Cone w t} (e : x ≡ y) →
               subst Compatible (cong observe e) (truncate x) ≡ truncate y
    required refl = refl

    enough : {x y : T.Cone w t} (e : observe x ≡ observe y) →
             subst Compatible e (truncate x) ≡ truncate y → x ≡ y
    enough {record { observe = x ; truncate = p }}
           {record { observe = .x ; truncate = .p }} refl refl = refl

  -- A fixed payload type has identity restriction, even if it has
  -- non-trivial loops. In a varying tower require a lift only for loops
  -- based at the actual image of a payload.
  module Higher (payload : ∀ n w t → Lifts (apply (down n) w {t} refl))
                (K : ∀ n → Kan (A n))
                (law : ∀ n → Preserves (down n) (K (suc n)) (K n)) where
    private
      cut-path : ∀ {a b : Cut {i}} (p : a ≡ b) → p ≡ refl
      cut-path refl = refl

    lift : ∀ n w t → Lifts (apply (T.drop n) w {t} refl)
    lift zero w t a p = refl , sym (cut-path p)
    lift (suc n) w t = Layer.M.lift (down n) (T.drop n) R w {t} refl λ where
      done → payload n w t
      delay → lift n w t
      (request _) → lift n w t

    ext : ∀ {w t} {x y : T.Cone w t} → (∀ n → observe x n ≡ observe y n) → x ≡ y
    ext {w} {t} {x} {y} h = Equality.enough (fst P.chosen) P.coherent
      where
        module E = Tower R (λ n → El (Stage n A) w t) (λ n → apply (T.drop n) w {t} refl)
        module P = E.Align (truncate x) (truncate y) h (λ n → lift n w t)

    module Diagram {r φ} (b : Tube all r φ) where
      stage : ∀ n → Tube (Stage n A) r φ
      cap (box (stage n) w) = observe (cap (box b w)) n
      wall (box (stage n) w) t p = observe (wall (box b w) t p) n
      attach (box (stage n) w) p = cong (λ a → observe a n) (attach (box b w) p)
      agree (box (stage n) w) t p q = cong (λ a → observe a n) (agree (box b w) t p q)
      base-res (stage n) f = cong (λ a → observe a n) (base-res b f)
      wall-res (stage n) f e p q = cong (λ a → observe a n) (wall-res b f e p q)

      matches : ∀ n → Matches (T.drop n) (stage (suc n)) (stage n)
      caps (matches n) w = truncate (cap (box b w)) n
      walls (matches n) w {t} refl p q = trans (truncate (wall (box b w) t p) n)
                                              (agree (box (stage n) w) t p q)

      module L = T.Limit K law stage matches

    kan : Kan all
    fill (kan b) = Diagram.L.solution b
    same (kan b) w = ext (Diagram.L.cap-law b w)
    on-wall (kan b) w t p = ext (Diagram.L.wall-law b w t p)
    natural (kan b) f e = ext (Diagram.L.natural-law b sq f e)

    laws : (∀ n → Laws (A n)) → Laws all
    unit (laws l) w t c = ext λ n → unit (stage-laws l n) w t (observe c n)
    comp (laws l) f g p q c = ext λ n → comp (stage-laws l n) f g p q (observe c n)

    -- Fill the pulled-back stages afresh. Any compatible packaging of
    -- these results, regardless of the proofs chosen, agrees with the
    -- restriction of the original cone. Exhibit one such packaging.
    module Restrict {Y : Set} (δ : X → Dim Y) (H : ∀ n → Kan (reindex δ (A n)))
                    (stable : ∀ n → Preserves (restriction δ (A n)) (K n) (H n))
                    {r φ} (b : Tube all r φ) (w : World Y) (t : Coord w) where
      module D = Dimensions δ K H stable
      original = fill (kan b) (pull δ w) t

      result : ∀ n → El (Stage n A) (pull δ w) t
      result n = fill (D.again n (Pull.tube δ (Diagram.stage b n))) w t

      at-stage : ∀ n → observe original n ≡ result n
      at-stage n = D.substitute n (Diagram.stage b n) w t

      again : T.Cone (pull δ w) t
      observe again = result
      truncate again n =
        trans (cong (apply (T.drop n) (pull δ w) refl) (sym (at-stage (suc n))))
              (trans (truncate original n) (at-stage n))

      unique : (c : T.Cone (pull δ w) t) → (∀ n → result n ≡ observe c n) → original ≡ c
      unique c h = ext (λ n → trans (at-stage n) (h n))

      substitute : original ≡ again
      substitute = unique again (λ _ → refl)

  -- As a corollary, set-valued payloads work for every restriction.
  module Sets (payload : ∀ n w t → IsSet (El (A n) w t)) =
    Higher (λ n w t x p → refl , payload n w t refl p)

-- With no time dependence, the payload restriction lifts *every* loop,
-- including a non-trivial self-equivalence in a univalent universe.
module Constant (R : Rules) (S : Signature) (commands : IsSet (Command S))
                {X i} (A : Line X i) where
  forget : Change fixed A A
  apply forget w refl x = x

  square : Square forget
  square f e x = refl

  module C = Limit R S commands {A = λ _ → A} (λ _ → forget) (λ _ → square)

  module Fill (K : Kan A) (stable : Preserves forget K K) =
    C.Higher (λ _ _ _ → identity-lifts) (λ _ → K) (λ _ → stable)
