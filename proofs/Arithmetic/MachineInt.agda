{-# OPTIONS --safe --without-K #-}

module Arithmetic.MachineInt where

open import Foundation
open import Arithmetic.Natural
open import Arithmetic.Integer
open import Arithmetic.Euclidean

-- Local integer ring helpers used to model bounded clamping and modular wrapping.
private
  plus-suc-l : (a b : ℕ) → plus (suc a) b ≡ suc (plus a b)
  plus-suc-l a zero = refl
  plus-suc-l a (suc b) = cong suc (plus-suc-l a b)

  plus-zero-l : (b : ℕ) → plus 0 b ≡ b
  plus-zero-l zero = refl
  plus-zero-l (suc b) = cong suc (plus-zero-l b)

  +ℤ-zero-l : (y : ℤ) → pos 0 +ℤ y ≡ y
  +ℤ-zero-l (pos b) = cong pos (plus-zero-l b)
  +ℤ-zero-l (neg b) = refl

  +ℤ-zero-r : (x : ℤ) → x +ℤ pos 0 ≡ x
  +ℤ-zero-r (pos a) = refl
  +ℤ-zero-r (neg a) = refl

  +ℤ-comm : (x y : ℤ) → x +ℤ y ≡ y +ℤ x
  +ℤ-comm (pos a) (pos b) =
    cong pos (trans (plus-correct a b) (trans (+-comm a b) (sym (plus-correct b a))))
  +ℤ-comm (pos a) (neg b) = refl
  +ℤ-comm (neg a) (pos b) = refl
  +ℤ-comm (neg a) (neg b) =
    cong (neg ∘ suc) (trans (plus-correct a b) (trans (+-comm a b) (sym (plus-correct b a))))

  dec : ℤ → ℤ
  dec x = x +ℤ neg 0

  inc-diff : (a b : ℕ) → inc (difference a b) ≡ difference (suc a) b
  inc-diff a zero = refl
  inc-diff zero (suc zero) = refl
  inc-diff zero (suc (suc b)) = refl
  inc-diff (suc a) (suc b) = inc-diff a b

  inc-diff-r : (b k : ℕ) → inc (difference b (suc k)) ≡ difference b k
  inc-diff-r zero zero = refl
  inc-diff-r zero (suc k) = refl
  inc-diff-r (suc b) zero = refl
  inc-diff-r (suc b) (suc k) = inc-diff-r b k

  dec-diff : (a b : ℕ) → dec (difference a b) ≡ difference a (suc b)
  dec-diff zero zero = refl
  dec-diff (suc a) zero = refl
  dec-diff zero (suc b) = refl
  dec-diff (suc a) (suc b) = dec-diff a b

  dec-diff-r : (b k : ℕ) → dec (difference b k) ≡ difference b (suc k)
  dec-diff-r = dec-diff

  inc-plus-l : (x y : ℤ) → inc (x +ℤ y) ≡ inc x +ℤ y
  inc-plus-l (pos a) (pos b) = cong pos (sym (plus-suc-l a b))
  inc-plus-l (pos a) (neg b) = inc-diff a (suc b)
  inc-plus-l (neg zero) (pos b) = trans (inc-diff-r b 0) (sym (+ℤ-zero-l (pos b)))
  inc-plus-l (neg (suc a)) (pos b) = inc-diff-r b (suc a)
  inc-plus-l (neg zero) (neg b) = cong inc (cong (neg ∘ suc) (plus-zero-l b))
  inc-plus-l (neg (suc a)) (neg b) = cong (λ n → inc (neg (suc n))) (plus-suc-l a b)

  dec-plus-l : (x y : ℤ) → dec (x +ℤ y) ≡ dec x +ℤ y
  dec-plus-l (pos zero) (pos b) = trans (cong (λ n → difference n 1) (plus-zero-l b)) (dec-diff-r b 0)
  dec-plus-l (pos (suc a)) (pos b) = cong (dec ∘ pos) (plus-suc-l a b)
  dec-plus-l (pos zero) (neg b) = cong (neg ∘ suc) (sym (plus-zero-l b))
  dec-plus-l (pos (suc a)) (neg b) = dec-diff a b
  dec-plus-l (neg a) (pos b) = dec-diff-r b (suc a)
  dec-plus-l (neg a) (neg b) = cong (neg ∘ suc) (sym (plus-suc-l a b))

  +ℤ-assoc : (x y z : ℤ) → (x +ℤ y) +ℤ z ≡ x +ℤ (y +ℤ z)
  +ℤ-assoc (pos zero) y z = trans (cong (_+ℤ z) (+ℤ-zero-l y)) (sym (+ℤ-zero-l (y +ℤ z)))
  +ℤ-assoc (pos (suc a)) y z =
    trans (cong (_+ℤ z) (sym (inc-plus-l (pos a) y)))
      (trans (sym (inc-plus-l (pos a +ℤ y) z))
        (trans (cong inc (+ℤ-assoc (pos a) y z)) (inc-plus-l (pos a) (y +ℤ z))))
  +ℤ-assoc (neg zero) y z =
    trans (cong (_+ℤ z) (sym (dec-plus-l (pos 0) y)))
      (trans (sym (dec-plus-l (pos 0 +ℤ y) z))
        (trans (cong dec (+ℤ-assoc (pos 0) y z)) (dec-plus-l (pos 0) (y +ℤ z))))
  +ℤ-assoc (neg (suc a)) y z =
    trans (cong (_+ℤ z) (sym (dec-plus-l (neg a) y)))
      (trans (sym (dec-plus-l (neg a +ℤ y) z))
        (trans (cong dec (+ℤ-assoc (neg a) y z)) (dec-plus-l (neg a) (y +ℤ z))))

  diff-self : (a : ℕ) → difference a a ≡ pos 0
  diff-self zero = refl
  diff-self (suc a) = diff-self a

  +ℤ-inv-r : (x : ℤ) → x +ℤ invert x ≡ pos 0
  +ℤ-inv-r (pos zero) = refl
  +ℤ-inv-r (pos (suc a)) = diff-self a
  +ℤ-inv-r (neg a) = diff-self a

  +ℤ-inv-l : (x : ℤ) → invert x +ℤ x ≡ pos 0
  +ℤ-inv-l x = trans (+ℤ-comm (invert x) x) (+ℤ-inv-r x)

-- Order properties on mathematical integers.
leNat-refl : (a : ℕ) → leNat a a ≡ true
leNat-refl zero = refl
leNat-refl (suc a) = leNat-refl a

leNat-trans : {a b c : ℕ} → leNat a b ≡ true → leNat b c ≡ true → leNat a c ≡ true
leNat-trans {zero} {b} {c} p q = refl
leNat-trans {suc a} {zero} {c} () q
leNat-trans {suc a} {suc b} {zero} p ()
leNat-trans {suc a} {suc b} {suc c} p q = leNat-trans {a} {b} {c} p q

leNat-total : (a b : ℕ) → leNat a b ≡ false → leNat b a ≡ true
leNat-total zero b ()
leNat-total (suc a) zero p = refl
leNat-total (suc a) (suc b) p = leNat-total a b p

leNat-antisym : {a b : ℕ} → leNat a b ≡ true → leNat b a ≡ true → a ≡ b
leNat-antisym {zero} {zero} p q = refl
leNat-antisym {zero} {suc b} p ()
leNat-antisym {suc a} {zero} () q
leNat-antisym {suc a} {suc b} p q = cong suc (leNat-antisym p q)

leNat-of-≤ : {a b : ℕ} → a ≤ b → leNat a b ≡ true
leNat-of-≤ bottom = refl
leNat-of-≤ (rise p) = leNat-of-≤ p

leNat-plus-r : (a r : ℕ) → leNat a (plus a r) ≡ true
leNat-plus-r a r = leNat-of-≤ (subst (a ≤_) (sym (plus-correct a r)) (below-sum a r))

leNat-plus-mono : {a r₁ r₂ : ℕ} → r₁ ≤ r₂ → leNat (plus a r₁) (plus a r₂) ≡ true
leNat-plus-mono {a} {r₁} {r₂} p =
  leNat-of-≤ (subst (λ x → x ≤ plus a r₂) (sym (plus-correct a r₁))
    (subst (λ y → a + r₁ ≤ y) (sym (plus-correct a r₂)) (go a p)))
  where
  go : (k : ℕ) → r₁ ≤ r₂ → k + r₁ ≤ k + r₂
  go zero q = q
  go (suc k) q = rise (go k q)

le-refl : (x : ℤ) → le x x ≡ true
le-refl (pos a) = leNat-refl a
le-refl (neg a) = leNat-refl a

le-trans : {x y z : ℤ} → le x y ≡ true → le y z ≡ true → le x z ≡ true
le-trans {pos a} {pos b} {pos c} p q = leNat-trans {a} {b} {c} p q
le-trans {pos a} {pos b} {neg c} p ()
le-trans {pos a} {neg b} {z} () q
le-trans {neg a} {pos b} {pos c} p q = refl
le-trans {neg a} {pos b} {neg c} p ()
le-trans {neg a} {neg b} {pos c} p q = refl
le-trans {neg a} {neg b} {neg c} p q = leNat-trans {c} {b} {a} q p

le-total : (x y : ℤ) → le x y ≡ false → le y x ≡ true
le-total (pos a) (pos b) p = leNat-total a b p
le-total (pos a) (neg b) p = refl
le-total (neg a) (pos b) ()
le-total (neg a) (neg b) p = leNat-total b a p

le-antisym : {x y : ℤ} → le x y ≡ true → le y x ≡ true → x ≡ y
le-antisym {pos a} {pos b} p q = cong pos (leNat-antisym {a} {b} p q)
le-antisym {pos a} {neg b} () q
le-antisym {neg a} {pos b} p ()
le-antisym {neg a} {neg b} p q = cong neg (leNat-antisym {a} {b} q p)

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A

-- Bounded interval [lo, hi] covering both unsigned and two's-complement signed ranges.
module Bounded (lo hi : ℤ) (valid : le lo hi ≡ true) where

  InRange : ℤ → Set
  InRange x = (le lo x ≡ true) × (le x hi ≡ true)

  record Val : Set where
    constructor mk
    field
      val : ℤ
      range : InRange val

  clamp : ℤ → ℤ
  clamp x with le lo x
  ... | false = lo
  ... | true with le x hi
  ...   | true = x
  ...   | false = hi

  clamp-range : (x : ℤ) → InRange (clamp x)
  clamp-range x with le lo x in p
  ... | false = le-refl lo , valid
  ... | true with le x hi in q
  ...   | true = p , q
  ...   | false = valid , le-refl hi

  clamp-id : {x : ℤ} → InRange x → clamp x ≡ x
  clamp-id {x} (p , q) with le lo x
  ... | false = abort (impossible p)
    where
    impossible : false ≡ true → ⊥
    impossible ()
  ... | true with le x hi
  ...   | true = refl
  ...   | false = abort (impossible q)
    where
    impossible : false ≡ true → ⊥
    impossible ()

  clamp-mono : {x y : ℤ} → le x y ≡ true → le (clamp x) (clamp y) ≡ true
  clamp-mono {x} {y} xy with le lo x in lx | le lo y in ly
  ... | false | false = le-refl lo
  ... | false | true with le y hi in yh
  ...   | true = ly
  ...   | false = valid
  clamp-mono {x} {y} xy | true | false =
    abort (impossible (trans (sym (le-trans {lo} {x} {y} lx xy)) ly))
    where
    impossible : true ≡ false → ⊥
    impossible ()
  clamp-mono {x} {y} xy | true | true with le x hi in xh | le y hi in yh
  ... | true | true = xy
  ... | true | false = xh
  ... | false | true = le-trans {hi} {x} {y} (le-total x hi xh) xy
  ... | false | false = le-refl hi

  decide-range : (x : ℤ) → Dec (InRange x)
  decide-range x with le lo x | le x hi
  ... | true | true = yes (refl , refl)
  ... | false | _ = no (λ { (() , _) })
  ... | true | false = no (λ { (_ , ()) })

  try-from : ℤ → Maybe Val
  try-from x with decide-range x
  ... | yes r = just (mk x r)
  ... | no _ = nothing

  try-from-sound : ∀ {x v} → try-from x ≡ just v → Val.val v ≡ x
  try-from-sound {x} eq with decide-range x
  try-from-sound {x} refl | yes _ = refl
  try-from-sound () | no _

  try-from-in-range : {x : ℤ} → InRange x → Σ Val (λ v → (try-from x ≡ just v) × (Val.val v ≡ x))
  try-from-in-range {x} r with decide-range x
  ... | yes r′ = mk x r′ , refl , refl
  ... | no nr = abort (nr r)

  try-from-out-of-range : {x : ℤ} → ¬ InRange x → try-from x ≡ nothing
  try-from-out-of-range {x} out with decide-range x
  ... | yes r = abort (out r)
  ... | no _ = refl

-- Modular wrapping into [lo, lo + m] with modulus (suc m).
module Wrap (lo : ℤ) (m : ℕ) where

  private
    le-neg-diff : (r b : ℕ) → le (neg b) (difference r (suc b)) ≡ true
    le-neg-diff zero b = leNat-refl b
    le-neg-diff (suc r) zero = refl
    le-neg-diff (suc r) (suc b) =
      le-trans {neg (suc b)} {neg b} {difference r (suc b)}
        (leNat-of-≤ (≤-step (≤-refl b))) (le-neg-diff r b)

    le-diff : {r₁ r₂ : ℕ} → (b : ℕ) → r₁ ≤ r₂ →
              le (difference r₁ (suc b)) (difference r₂ (suc b)) ≡ true
    le-diff {zero} {r₂} b p = le-neg-diff r₂ b
    le-diff {suc r₁} {zero} b ()
    le-diff {suc r₁} {suc r₂} zero (rise p) = leNat-of-≤ p
    le-diff {suc r₁} {suc r₂} (suc b) (rise p) = le-diff b p

    le-shift-go : (z : ℤ) {r₁ r₂ : ℕ} → r₁ ≤ r₂ → le (z +ℤ pos r₁) (z +ℤ pos r₂) ≡ true
    le-shift-go (pos a) p = leNat-plus-mono p
    le-shift-go (neg b) p = le-diff b p

    le-shift : {r₁ r₂ : ℕ} → r₁ ≤ r₂ → le (lo +ℤ pos r₁) (lo +ℤ pos r₂) ≡ true
    le-shift = le-shift-go lo

    le-lo-shift-go : (z : ℤ) (r : ℕ) → le z (z +ℤ pos r) ≡ true
    le-lo-shift-go (pos a) r = leNat-plus-r a r
    le-lo-shift-go (neg b) r = le-neg-diff r b

    le-lo-shift : (r : ℕ) → le lo (lo +ℤ pos r) ≡ true
    le-lo-shift = le-lo-shift-go lo

  wrap-rem : ℤ → ℕ
  wrap-rem x = Solution.r (solve m (x +ℤ invert lo))

  wrap : ℤ → ℤ
  wrap x = lo +ℤ pos (wrap-rem x)

  wrap-in-range : (x : ℤ) → (le lo (wrap x) ≡ true) × (le (wrap x) (lo +ℤ pos m) ≡ true)
  wrap-in-range x =
    le-lo-shift (wrap-rem x) , le-shift (Solution.bound (solve m (x +ℤ invert lo)))

  wrap-id : {r : ℕ} → r ≤ m → wrap (lo +ℤ pos r) ≡ lo +ℤ pos r
  wrap-id {r} p = cong (λ k → lo +ℤ pos k) same-rem
    where
    shifted : (lo +ℤ pos r) +ℤ invert lo ≡ pos r
    shifted =
      trans (+ℤ-assoc lo (pos r) (invert lo))
        (trans (cong (lo +ℤ_) (+ℤ-comm (pos r) (invert lo)))
          (trans (sym (+ℤ-assoc lo (invert lo) (pos r)))
            (trans (cong (_+ℤ pos r) (+ℤ-inv-r lo)) (+ℤ-zero-l (pos r)))))

    sol = solve m ((lo +ℤ pos r) +ℤ invert lo)
    q₀ = Solution.q sol
    r₀ = Solution.r sol
    bound₀ = Solution.bound sol

    match-block : value m q₀ r₀ ≡ pos r
    match-block = trans (Solution.equation sol) shifted

    match-pair : (q₀ ≡ pos 0) × (r₀ ≡ r)
    match-pair = one-block q₀ (pos 0) bound₀ p (trans match-block (sym (positive m 0 r)))

    same-rem : r₀ ≡ r
    same-rem = snd match-pair

-- Signed two's-complement corner cases: min = -(k+1), max = k, modulus = 2*(k+1).
module SignedCorner (k : ℕ) where

  minℤ : ℤ
  minℤ = neg k

  maxℤ : ℤ
  maxℤ = pos k

  open Bounded minℤ maxℤ refl
  open Wrap minℤ (suc (k + k))

  negate-sat : ℤ → ℤ
  negate-sat x = clamp (invert x)

  negate-wrap : ℤ → ℤ
  negate-wrap x = wrap (invert x)

  negate-checked : ℤ → Maybe Val
  negate-checked x = try-from (invert x)

  private
    not-le-suc-k : leNat (suc k) k ≡ true → ⊥
    not-le-suc-k p = go k p
      where
      go : (n : ℕ) → leNat (suc n) n ≡ true → ⊥
      go zero ()
      go (suc n) q = go n q

  negate-sat-min : negate-sat minℤ ≡ maxℤ
  negate-sat-min with leNat (suc k) k in q
  ... | false = refl
  ... | true = abort (not-le-suc-k q)

  negate-checked-min : negate-checked minℤ ≡ nothing
  negate-checked-min = try-from-out-of-range (λ { (_ , hi) → not-le-suc-k hi })

  negate-wrap-min : negate-wrap minℤ ≡ minℤ
  negate-wrap-min =
    trans (cong (λ r → minℤ +ℤ pos r) rem-zero) (+ℤ-zero-r minℤ)
    where
    m = suc (k + k)
    input = invert minℤ +ℤ invert minℤ
    sol = solve m input

    sum-eq : input ≡ pos (suc m)
    sum-eq = cong pos (trans (plus-correct (suc k) (suc k)) (cong suc (+-suc k k)))

    one-eq : value m (pos 1) 0 ≡ pos (suc m)
    one-eq = trans (positive m 1 0) (cong pos (trans (+-zero (suc m + 0)) (+-zero (suc m))))

    rem-zero : Solution.r sol ≡ 0
    rem-zero = snd (one-block (Solution.q sol) (pos 1) (Solution.bound sol) bottom
      (trans (Solution.equation sol) (trans sum-eq (sym one-eq))))

  -- Truncating division by -1 negates the dividend, matching the exact corner behavior of negation.
  div-by-neg-one-sat : ℤ → ℤ
  div-by-neg-one-sat = negate-sat

  div-by-neg-one-wrap : ℤ → ℤ
  div-by-neg-one-wrap = negate-wrap

  div-by-neg-one-checked : ℤ → Maybe Val
  div-by-neg-one-checked = negate-checked

  rem-by-neg-one : ℤ → ℤ
  rem-by-neg-one _ = pos 0

  div-sat-min-neg-one : div-by-neg-one-sat minℤ ≡ maxℤ
  div-sat-min-neg-one = negate-sat-min

  div-wrap-min-neg-one : div-by-neg-one-wrap minℤ ≡ minℤ
  div-wrap-min-neg-one = negate-wrap-min

  div-checked-min-neg-one : div-by-neg-one-checked minℤ ≡ nothing
  div-checked-min-neg-one = negate-checked-min

  rem-min-neg-one-range : InRange (rem-by-neg-one minℤ)
  rem-min-neg-one-range = refl , refl
