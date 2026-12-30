{-# OPTIONS --safe --without-K #-}

-- Depth-limited conversion for a resolved first-order tree. A check
-- at depth zero can still recognize identical syntax. Exposing a
-- transparent head does not charge the depth of its projected child.
module Inference.Comparison where

open import Foundation
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? using
  (Code; ref; _∙_; Program; program; Body; use; empty; returns; Choice; miss; hit; lookup; inj; _⊛_)
open import Arithmetic.Natural using (_≤_; bottom; rise; ≤-refl; ≤-step; ≤-trans; predecessor; unrise)
open import Cartesian.Decision using (and?; Decide)
import Inference.Conversion as C
open C using (Term; name; _·_; delta; normal; _≈_; embed; callee)

private
  variable
    x y : Term
    xs ys : List Term

-- Compare the unreduced syntax left at the cutoff. A global is
-- identified by its module position. We also check its instruction
-- and instantiated classifier, without looking at the reported reduct.
mutual
  Same : Term → Term → Set
  Same (name i) (name j) = i ≡ j
  Same (x · y) (u · v) = Same x u × Same y v
  Same (delta c p x xs) (delta d q y ys) =
    (callee c ≡ callee d) × (returns p ≡ returns q) × Same x y × AllSame xs ys
  Same _ _ = ⊥

  AllSame : List Term → List Term → Set
  AllSame [] [] = ⊤
  AllSame (x ∷ xs) (y ∷ ys) = Same x y × AllSame xs ys
  AllSame _ _ = ⊥

private
  instruction : Decide Body
  instruction empty empty = yes refl
  instruction (use i) (use j) with nat? i j
  ... | yes p = yes (cong use p)
  ... | no n = no (n ∘ cong (λ { (use v) → v ; empty → 0 }))
  instruction empty (use _) = no λ ()
  instruction (use _) empty = no λ ()

  mutual
    check : ∀ x y → Dec (Same x y)
    check (name i) (name j) = nat? i j
    check (x · y) (u · v) = and? (check x u) (check y v)
    check (delta c p t xs) (delta d q u ys) = and? (nat? (callee c) (callee d))
      (and? (instruction (returns p) (returns q)) (and? (check t u) (many xs ys)))
    check (name _) (_ · _) = no id
    check (name _) (delta _ _ _ _) = no id
    check (_ · _) (name _) = no id
    check (_ · _) (delta _ _ _ _) = no id
    check (delta _ _ _ _) (name _) = no id
    check (delta _ _ _ _) (_ · _) = no id

    many : ∀ xs ys → Dec (AllSame xs ys)
    many [] [] = yes tt
    many (x ∷ xs) (y ∷ ys) = and? (check x y) (many xs ys)
    many [] (_ ∷ _) = no id
    many (_ ∷ _) [] = no id

  mutual
    agrees : ∀ x y → Same x y → normal x ≡ normal y
    agrees (name i) (name j) e = cong (hit ∘ ref) e
    agrees (x · y) (u · v) (p , q) = cong₂ _⊛_ (agrees x u p) (agrees y v q)
    agrees (delta _ (program _ empty) t xs) (delta _ (program _ .empty) u ys) (_ , refl , p , _) =
      cong (hit (ref 0) ⊛_) (agrees t u p)
    agrees (delta _ (program _ (use i)) t xs) (delta _ (program _ .(use i)) u ys) (_ , refl , _ , ps) =
      selected i xs ys ps
    agrees (name _) (_ · _) ()
    agrees (name _) (delta _ _ _ _) ()
    agrees (_ · _) (name _) ()
    agrees (_ · _) (delta _ _ _ _) ()
    agrees (delta _ _ _ _) (name _) ()
    agrees (delta _ _ _ _) (_ · _) ()

    selected : ∀ i xs ys → AllSame xs ys → C.select i xs ≡ C.select i ys
    selected _ [] [] _ = refl
    selected zero (x ∷ _) (y ∷ _) (p , _) = agrees x y p
    selected (suc i) (_ ∷ xs) (_ ∷ ys) (_ , ps) = selected i xs ys ps
    selected _ [] (_ ∷ _) ()
    selected _ (_ ∷ _) [] ()

  identical : ∀ t → Same (embed t) (embed t)
  identical (ref _) = refl
  identical (x ∙ y) = identical x , identical y

-- Each rigid head specifies which children start a fresh comparison.
-- The depth is a sufficient bound, shared using max, never a sum.
maximum : ℕ → ℕ → ℕ
maximum zero n = n
maximum (suc m) zero = suc m
maximum (suc m) (suc n) = suc (maximum m n)

lower : ∀ m n → (m ≤ maximum m n) × (n ≤ maximum m n)
lower zero n = bottom , ≤-refl n
lower (suc m) zero = ≤-refl _ , bottom
lower (suc m) (suc n) = let a , b = lower m n in rise a , rise b

record Plan (x : Term) : Set where
  constructor plan
  field
    at-depth : ℕ → Term
    depth : ℕ
    initial : at-depth 0 ≡ x
    safe : ∀ n → x ≈ at-depth n
    complete : ∀ n → depth ≤ n → ∀ {v} → normal x ≡ hit v → at-depth n ≡ embed v
open Plan public

atom : ∀ i → Plan (name i)
atom i = plan (λ _ → name i) 0 refl (λ _ → C.same) (λ _ _ h → cong embed (inj h))

infixl 7 _◇_
_◇_ : Plan x → Plan y → Plan (x · y)
at-depth (a ◇ b) n = at-depth a n · at-depth b n
depth (a ◇ b) = maximum (depth a) (depth b)
initial (a ◇ b) = cong₂ _·_ (initial a) (initial b)
safe (a ◇ b) n = C.rigid (safe a n) (safe b n)
complete (_◇_ {x} {y} a b) n bound h with normal x in l | normal y in r | h
... | miss | _ | ()
... | hit _ | miss | ()
... | hit _ | hit _ | e =
  let left , right = lower (depth a) (depth b)
  in trans (cong₂ _·_ (complete a n (≤-trans left bound) l) (complete b n (≤-trans right bound) r))
    (cong embed (inj e))

-- A rigid subtree with no pending head never needs fuel.
private
  later : ℕ → ℕ
  later 0 = 0
  later (suc d) = suc (suc d)

  resume : ∀ d n → later d ≤ n → d ≤ predecessor n
  resume zero _ _ = bottom
  resume (suc d) n h = unrise h

child : Plan x → Plan x
at-depth (child a) n = at-depth a (predecessor n)
depth (child a) = later (depth a)
initial (child a) = initial a
safe (child a) n = safe a (predecessor n)
complete (child a) n h = complete a (predecessor n) (resume (depth a) n h)

-- An entire weak-head reduction is one comparison at positive depth.
-- A chain of projections is therefore independent of the depth of
-- the rigid context in which the projections occur.
expose : x ≈ y → Plan y → Plan x
at-depth (expose {x = x} _ a) zero = x
at-depth (expose _ a) (suc n) = at-depth a (suc n)
depth (expose _ a) = maximum 1 (depth a)
initial (expose _ _) = refl
safe (expose _ _) zero = C.same
safe (expose e a) (suc n) = C.chain e (safe a (suc n))
complete (expose _ a) zero h = abort (bad (≤-trans (fst (lower 1 (depth a))) h))
  where
    bad : 1 ≤ 0 → ⊥
    bad ()
complete (expose e a) (suc n) h p =
  complete a _ (≤-trans (snd (lower 1 (depth a))) h) (trans (sym (C.sound e)) p)

data Stack : List Term → Set where
  done : Stack []
  push : Plan x → Stack xs → Stack (x ∷ xs)

private
  project : ∀ {c f t} i {ts} → Stack ts → Plan (delta c (program f (use i)) t ts)
  project {c} {f} {t} i {ts} ps = select i ps refl
    where
      -- Preserve the original argument list when searching in its tail.
      select : ∀ j {ys} → Stack ys → lookup i ts ≡ lookup j ys →
        Plan (delta c (program f (use i)) t ts)
      select j done h = plan (λ _ → delta c (program f (use i)) t ts)
        0 refl (λ _ → C.same) (λ n bound e → abort (bad i ts h e))
        where
          bad : ∀ i xs {z} → lookup i xs ≡ miss → C.select i xs ≡ hit z → ⊥
          bad _ [] _ ()
          bad zero (_ ∷ _) ()
          bad (suc i) (_ ∷ xs) p q = bad i xs p q
      select zero (push a _) h = expose (C.project h) a
      select (suc j) (push _ rest) h = select j rest h

call : ∀ c p {t ts} → Plan t → Stack ts → Plan (delta c p t ts)
call c (program f empty) a _ = expose C.construct (atom 0 ◇ child a)
call c (program f (use i)) _ ps = project i ps

private
  answer : ∀ {A : Set} → Dec A → Bool
  answer (yes _) = true
  answer (no _) = false

  accepted : ∀ {A : Set} (d : Dec A) → answer d ≡ true → A
  accepted (yes p) _ = p
  accepted (no _) ()

  accepts : ∀ {A : Set} (d : Dec A) → A → answer d ≡ true
  accepts (yes _) _ = refl
  accepts (no bad) h = abort (bad h)

equal : Plan x → Plan y → ℕ → Bool
equal a b n = answer (check (at-depth a n) (at-depth b n))

module Compare {x y u v} (a : Plan x) (b : Plan y)
    (p : normal x ≡ hit u) (q : normal y ≡ hit v) where
  private module Logical = C.Compare {x} {y} p q

  sound : ∀ n → equal a b n ≡ true → x ≈ y
  sound n h = Logical.complete (inj (trans (sym p) (trans (C.sound (safe a n))
    (trans (agrees (at-depth a n) (at-depth b n) (accepted (check (at-depth a n) (at-depth b n)) h)) (trans (sym (C.sound (safe b n))) q)))))

  sufficient : ∀ n → depth a ≤ n → depth b ≤ n → x ≈ y → equal a b n ≡ true
  sufficient n l r e =
    let a′ = complete a n l p
        b′ = complete b n r (trans q (cong hit (sym (Logical.reflects e))))
    in accepts (check (at-depth a n) (at-depth b n)) (subst (λ z → Same z (at-depth b n))
      (sym a′) (subst (Same (embed u)) (sym b′) (identical u)))

  -- A false answer can be read as non-convertibility only under a
  -- sufficient bound. Otherwise the independent decider can produce
  -- both a proof of conversion and a depth at which it succeeds.
  bound = maximum (depth a) (depth b)
  eventually : ∀ n → bound ≤ n → x ≈ y → equal a b n ≡ true
  eventually n h = let l , r = lower (depth a) (depth b)
    in sufficient n (≤-trans l h) (≤-trans r h)

  classify : ∀ n → equal a b n ≡ false →
    (¬ (x ≈ y)) ⊎ ((x ≈ y) × (¬ (bound ≤ n)) × (equal a b bound ≡ true))
  classify n h with Logical.decide
  ... | no bad = inl bad
  ... | yes e = inr (e , (λ z → bad (trans (sym h) (eventually n z e))) ,
      eventually bound (≤-refl _) e)
    where
      bad : false ≡ true → ⊥
      bad ()
