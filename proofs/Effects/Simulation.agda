{-# OPTIONS --safe --without-K #-}

module Effects.Simulation where

open import Foundation
open import Effects.Tree
open import Effects.Scoped

private
  variable
    i j k l m n : Level
    A : Set i
    B : Set j
    C : Set k
    D : Set l
    R : Set
    S T M N : Signature

-- In addition to returning related results and issuing the same requests,
-- related blocks agree on the discard path at *every* suspension.
data Sim {i j k} {S M : Signature} {A : Set i} {B : Set j}
         (P : A → B → Set k) : Block S M A → Block S M B → Set (i ⊔ j ⊔ k) where
  value : ∀ {a b} → P a b → Sim P (yield a) (yield b)
  request-at : ∀ q {f g d d′} → ((r : Reply S q) → Sim P (f r) (g r)) → d ≈ d′ →
               Sim P (suspend q f d) (suspend q g d′)
  obligated : ∀ q {f g} → ((r : Reply M q) → Sim P (f r) (g r)) →
              Sim P (require q f) (require q g)

infix 3 _∼_
_∼_ : Block S M A → Block S M A → Set _
_∼_ = Sim _≡_

identical : (x : Block S M A) → x ∼ x
identical (yield a) = value refl
identical (suspend q k d) = request-at q (λ r → identical (k r)) (same d)
identical (require q k) = obligated q (λ r → identical (k r))

private
  variable
    P : A → B → Set m
    Q : C → D → Set n

sequence : {x : Block S M A} {y : Block S M B}
           (f : A → Block S M C) (g : B → Block S M D) →
           Sim P x y → (∀ {a b} → P a b → Sim Q (f a) (g b)) →
           Sim Q (x then f) (y then g)
sequence f g (value p) h = h p
sequence f g (request-at q k e) h = request-at q (λ r → sequence f g (k r) h) e
sequence f g (obligated q k) h = obligated q λ r → sequence f g (k r) h

ordinary-rel : {x : Tree S A} {y : Tree S B} → Rel P x y →
               Sim {M = M} P (ordinary x) (ordinary y)
ordinary-rel (result p) = value p
ordinary-rel (step q k) = request-at q (λ r → ordinary-rel (k r)) (result refl)

mandatory-rel : {x : Tree M A} {y : Tree M B} → Rel P x y →
                Sim {S = S} P (mandatory x) (mandatory y)
mandatory-rel (result p) = value p
mandatory-rel (step q k) = obligated q λ r → mandatory-rel (k r)

combine : {x y d e : Tree M ⊤} → x ≈ y → d ≈ e → (x ∙ d) ≈ (y ∙ e)
combine {d = d} {e} p q = congruent (λ _ → d) (λ _ → e) p (λ _ → q)

defer-rel : {x : Block S M A} {y : Block S M B} {d e : Tree M ⊤} →
            d ≈ e → Sim P x y → Sim P (defer d x) (defer e y)
defer-rel p (value {a} {b} v) =
  sequence (λ _ → yield a) (λ _ → yield b) (mandatory-rel p) (λ _ → value v)
defer-rel p (request-at q k e) = request-at q (λ r → defer-rel p (k r)) (combine e p)
defer-rel p (obligated q k) = obligated q λ r → defer-rel p (k r)

release-cong : (serve : Service M N) {x y : Tree (M ⊕ N) A} →
               x ≈ y → release serve x ≈ release serve y
release-cong serve (result refl) = result refl
release-cong serve (step (inr q) h) = step q λ r → release-cong serve (h r)
release-cong serve (step (inl q) {f} {g} h) =
  congruent (release serve ∘ f) (release serve ∘ g) (same (serve q)) λ r → release-cong serve (h r)

holding-cong : {d e : Tree M ⊤} (x : Block S M A) (f g : A → Block S M B) →
               d ≈ e → (∀ a → f a ∼ g a) → holding d x f ∼ holding e x g
holding-cong (yield a) f g p h = h a
holding-cong (suspend q k d) f g p h =
  request-at q (λ r → holding-cong (k r) f g p h) (combine (same d) p)
holding-cong (require q k) f g p h = obligated q λ r → holding-cong (k r) f g p h

execute-cong : (f g : R → Block T M B) {d e : Tree M ⊤} (arm : Tree M ⊤)
               (script : Script T M R B) → d ≈ e → (∀ r → f r ∼ g r) →
               execute f d arm script ∼ execute g e arm script
execute-cong f g arm (leave b) p h =
  sequence (λ _ → yield b) (λ _ → yield b) (mandatory-rel (combine (same arm) p)) λ _ → value refl
execute-cong f g arm (resume r after) p h =
  defer-rel (same arm) (sequence after after (h r) λ { {a} refl → identical (after a) })
execute-cong f g arm (prefix x k) p h =
  holding-cong x (λ a → execute f _ arm (k a)) (λ a → execute g _ arm (k a))
               (combine (same arm) p) λ a → execute-cong f g arm (k a) p h
execute-cong f g arm (register job script) p h =
  execute-cong f g (job ∙ arm) script p h

enter-cong : (f g : R → Block T M B) {d e : Tree M ⊤} (arm : Arm T M R B) →
             d ≈ e → (∀ r → f r ∼ g r) → enter f d arm ∼ enter g e arm
enter-cong f g (explicit body) p h =
  sequence (λ _ → body) (λ _ → body) (mandatory-rel p) λ _ → identical body
enter-cong f g (named script) p h = execute-cong f g (done tt) script p h

-- The normal-result clauses can erase different representations. The
-- same operation clause may inspect either resumption's common result.
handle-rel : {x : Block (S ⊕ T) (M ⊕ N) A} {y : Block (S ⊕ T) (M ⊕ N) B}
             (ret : A → Block T N C) (out : B → Block T N C)
             (arms : Arms S T N C) (serve : Service M N) →
             (∀ {a b} → P a b → ret a ∼ out b) → Sim P x y →
             handle ret arms serve x ∼ handle out arms serve y
handle-rel ret out arms serve normal (value p) = normal p
handle-rel ret out arms serve normal (request-at (inr q) k e) =
  request-at q (λ r → handle-rel ret out arms serve normal (k r)) (release-cong serve e)
handle-rel ret out arms serve normal (request-at (inl q) {f} {g} k e) =
  enter-cong (handle ret arms serve ∘ f) (handle out arms serve ∘ g) (arms q)
             (release-cong serve e) λ r → handle-rel ret out arms serve normal (k r)
handle-rel ret out arms serve normal (obligated (inr q) k) =
  obligated q λ r → handle-rel ret out arms serve normal (k r)
handle-rel ret out arms serve normal (obligated (inl q) {f} {g} k) =
  sequence (handle ret arms serve ∘ f) (handle out arms serve ∘ g)
           (identical (mandatory (serve q))) λ { {r} refl → handle-rel ret out arms serve normal (k r) }

finish-rel : {x : Block ∅ M A} {y : Block ∅ M B}
             (ret : A → Tree T C) (out : B → Tree T C) (arms : Survivor M T C) →
             (∀ {a b} → P a b → ret a ≈ out b) → Sim P x y →
             finish ret arms x ≈ finish out arms y
finish-rel ret out arms normal (value p) = normal p
finish-rel ret out arms normal (request-at () _ _)
finish-rel ret out arms normal (obligated q {f} {g} k) =
  congruent (λ h → finish ret arms (f (fst h)) >>= snd h)
            (λ h → finish out arms (g (fst h)) >>= snd h)
            (same (arms q)) λ h →
    congruent (snd h) (snd h) (finish-rel ret out arms normal (k (fst h))) λ c → same (snd h c)

-- Discharging a cleanup through a boundary while the block is live
-- issues exactly the requests that would be forwarded during discard.
-- Only the actual normal path subsequently runs its result clause.
mandatory-prefix : (x : Tree N A) (k : A → Tree N B)
                   (f : A → Block T N C) (g : B → Block T N C) →
                   (∀ a → f a ∼ (mandatory (k a) then g)) →
                   (mandatory x then f) ∼ (mandatory (x >>= k) then g)
mandatory-prefix (done a) k f g h = h a
mandatory-prefix (ask q p) k f g h = obligated q λ r → mandatory-prefix (p r) k f g h

same-provider : (ret : A → Block T N B) (arms : Arms S T N B) (serve : Service M N)
                (action : Tree (M ⊕ N) A) →
                handle ret arms serve (mandatory action) ∼ (mandatory (release serve action) then ret)
same-provider ret arms serve (done a) = identical (ret a)
same-provider ret arms serve (ask (inr q) k) =
  obligated q λ r → same-provider ret arms serve (k r)
same-provider ret arms serve (ask (inl q) k) =
  mandatory-prefix (serve q) (λ r → release serve (k r))
    (λ r → handle ret arms serve (mandatory (k r))) ret
    (λ r → same-provider ret arms serve (k r))
