{-# OPTIONS --safe --without-K #-}

module Arithmetic.Rational where

open import Foundation
open import Arithmetic.Natural
open import Arithmetic.Integer
open import Arithmetic.Euclidean using (Nonzero)

-- Unreduced integer-ratio model of exact rationals with positive denominator.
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

  inc-plus-l : (x y : ℤ) → inc (x +ℤ y) ≡ inc x +ℤ y
  inc-plus-l (pos a) (pos b) = cong pos (sym (plus-suc-l a b))
  inc-plus-l (pos a) (neg b) = inc-diff a (suc b)
  inc-plus-l (neg zero) (pos b) = trans (inc-diff-r b 0) (sym (+ℤ-zero-l (pos b)))
  inc-plus-l (neg (suc a)) (pos b) = inc-diff-r b (suc a)
  inc-plus-l (neg zero) (neg b) = cong inc (cong (neg ∘ suc) (plus-zero-l b))
  inc-plus-l (neg (suc a)) (neg b) = cong (λ n → inc (neg (suc n))) (plus-suc-l a b)

  inc-plus-r : (x y : ℤ) → inc (x +ℤ y) ≡ x +ℤ inc y
  inc-plus-r x y = trans (cong inc (+ℤ-comm x y)) (trans (inc-plus-l y x) (+ℤ-comm (inc y) x))

  dec-plus-l : (x y : ℤ) → dec (x +ℤ y) ≡ dec x +ℤ y
  dec-plus-l (pos zero) (pos b) = trans (cong (λ n → difference n 1) (plus-zero-l b)) (dec-diff b 0)
  dec-plus-l (pos (suc a)) (pos b) = cong dec (cong pos (plus-suc-l a b))
  dec-plus-l (pos zero) (neg b) = cong (neg ∘ suc) (sym (plus-zero-l b))
  dec-plus-l (pos (suc a)) (neg b) = dec-diff a b
  dec-plus-l (neg a) (pos b) = dec-diff b (suc a)
  dec-plus-l (neg a) (neg b) = cong (neg ∘ suc) (sym (plus-suc-l a b))

  dec-plus-r : (x y : ℤ) → dec (x +ℤ y) ≡ x +ℤ dec y
  dec-plus-r x y = trans (cong dec (+ℤ-comm x y)) (trans (dec-plus-l y x) (+ℤ-comm (dec y) x))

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

  *-zero-r : (a : ℕ) → a * 0 ≡ 0
  *-zero-r zero = refl
  *-zero-r (suc a) = *-zero-r a

  *-suc-r : (a b : ℕ) → a * suc b ≡ a + a * b
  *-suc-r zero b = refl
  *-suc-r (suc a) b = cong suc (trans (cong (b +_) (*-suc-r a b)) (+-swap b a (a * b)))

  *-comm : (a b : ℕ) → a * b ≡ b * a
  *-comm zero b = sym (*-zero-r b)
  *-comm (suc a) b = trans (cong (b +_) (*-comm a b)) (sym (*-suc-r b a))

  *-one-r : (a : ℕ) → a * 1 ≡ a
  *-one-r a = trans (*-suc-r a 0) (trans (cong (a +_) (*-zero-r a)) (+-zero a))

  *-cancel-r : (m : ℕ) {a b : ℕ} → a * suc m ≡ b * suc m → a ≡ b
  *-cancel-r m {zero} {zero} eq = refl
  *-cancel-r m {zero} {suc b} ()
  *-cancel-r m {suc a} {zero} ()
  *-cancel-r m {suc a} {suc b} eq = cong suc (*-cancel-r m (cancel-left (suc m) eq))

  *ℤ-zero-l : (y : ℤ) → pos 0 *ℤ y ≡ pos 0
  *ℤ-zero-l (pos zero) = refl
  *ℤ-zero-l (pos (suc m)) = refl
  *ℤ-zero-l (neg m) = refl

  neg-mul-comm : (a b : ℕ) → b + a * suc b ≡ a + b * suc a
  neg-mul-comm a b =
    trans (cong (b +_) (*-suc-r a b))
      (trans (sym (+-assoc b a (a * b)))
        (trans (cong (_+ (a * b)) (+-comm b a))
          (trans (cong (λ n → (a + b) + n) (*-comm a b))
            (trans (+-assoc a b (b * a)) (cong (a +_) (sym (*-suc-r b a)))))))

  *ℤ-comm : (x y : ℤ) → x *ℤ y ≡ y *ℤ x
  *ℤ-comm (pos zero) y = *ℤ-zero-l y
  *ℤ-comm (pos (suc a)) (pos zero) = refl
  *ℤ-comm (pos (suc a)) (pos (suc b)) = cong pos (*-comm (suc a) (suc b))
  *ℤ-comm (pos (suc a)) (neg b) = cong neg (neg-mul-comm a b)
  *ℤ-comm (neg a) (pos zero) = refl
  *ℤ-comm (neg a) (pos (suc b)) = cong neg (neg-mul-comm a b)
  *ℤ-comm (neg a) (neg b) = cong pos (*-comm (suc a) (suc b))

  scale-zero : (x : ℤ) → scale 0 x ≡ x
  scale-zero (pos q) = cong pos (*-one-r q)
  scale-zero (neg q) = cong neg (*-one-r q)

  *ℤ-one-r : (x : ℤ) → x *ℤ pos 1 ≡ x
  *ℤ-one-r = scale-zero

  *ℤ-one-l : (x : ℤ) → pos 1 *ℤ x ≡ x
  *ℤ-one-l x = trans (*ℤ-comm (pos 1) x) (scale-zero x)

  scale-suc : (n : ℕ) (x : ℤ) → scale (suc n) x ≡ scale n x +ℤ x
  scale-suc n (pos q) =
    cong pos (trans (*-suc-r q (suc n)) (trans (+-comm q (q * suc n)) (sym (plus-correct (q * suc n) q))))
  scale-suc n (neg q) =
    cong neg (trans (cong (suc n +_) (*-suc-r q (suc n)))
      (trans (cong suc (+-swap n q (q * suc n)))
        (trans (cong suc (+-comm q (n + q * suc n)))
          (cong suc (sym (plus-correct (n + q * suc n) q))))))

  scale-invert : (m : ℕ) (x : ℤ) → scale m (invert x) ≡ invert (scale m x)
  scale-invert m (pos zero) = refl
  scale-invert m (pos (suc q)) = refl
  scale-invert m (neg q) = refl

  *ℤ-invert-r : (x y : ℤ) → x *ℤ invert y ≡ invert (x *ℤ y)
  *ℤ-invert-r x (pos zero) = refl
  *ℤ-invert-r x (pos (suc m)) = scale-invert m x
  *ℤ-invert-r x (neg m) = trans (sym (double (scale m x))) (cong invert (sym (scale-invert m x)))

  *ℤ-invert-l : (x y : ℤ) → invert x *ℤ y ≡ invert (x *ℤ y)
  *ℤ-invert-l x y = trans (*ℤ-comm (invert x) y) (trans (*ℤ-invert-r y x) (cong invert (*ℤ-comm y x)))

  *ℤ-inc-r : (x y : ℤ) → x *ℤ inc y ≡ x *ℤ y +ℤ x
  *ℤ-inc-r x (pos zero) = trans (scale-zero x) (sym (+ℤ-zero-l x))
  *ℤ-inc-r x (pos (suc n)) = scale-suc n x
  *ℤ-inc-r x (neg zero) = sym (trans (cong (_+ℤ x) (scale-zero (invert x))) (+ℤ-inv-l x))
  *ℤ-inc-r x (neg (suc n)) =
    sym (trans (cong (_+ℤ x) (scale-suc n (invert x)))
      (trans (+ℤ-assoc (scale n (invert x)) (invert x) x)
        (trans (cong (scale n (invert x) +ℤ_) (+ℤ-inv-l x)) (+ℤ-zero-r (scale n (invert x))))))

  *ℤ-dec-r : (x y : ℤ) → x *ℤ dec y ≡ x *ℤ y +ℤ invert x
  *ℤ-dec-r x (pos zero) = trans (scale-zero (invert x)) (sym (+ℤ-zero-l (invert x)))
  *ℤ-dec-r x (pos (suc zero)) = sym (trans (cong (_+ℤ invert x) (scale-zero x)) (+ℤ-inv-r x))
  *ℤ-dec-r x (pos (suc (suc n))) =
    sym (trans (cong (_+ℤ invert x) (scale-suc n x))
      (trans (+ℤ-assoc (scale n x) x (invert x))
        (trans (cong (scale n x +ℤ_) (+ℤ-inv-r x)) (+ℤ-zero-r (scale n x)))))
  *ℤ-dec-r x (neg n) = scale-suc n (invert x)

  *ℤ-distrib-l : (x y z : ℤ) → x *ℤ (y +ℤ z) ≡ (x *ℤ y) +ℤ (x *ℤ z)
  *ℤ-distrib-l x y (pos zero) = trans (cong (x *ℤ_) (+ℤ-zero-r y)) (sym (+ℤ-zero-r (x *ℤ y)))
  *ℤ-distrib-l x y (pos (suc n)) =
    trans (cong (x *ℤ_) (sym (inc-plus-r y (pos n))))
      (trans (*ℤ-inc-r x (y +ℤ pos n))
        (trans (cong (_+ℤ x) (*ℤ-distrib-l x y (pos n)))
          (trans (+ℤ-assoc (x *ℤ y) (x *ℤ pos n) x)
            (cong ((x *ℤ y) +ℤ_) (sym (*ℤ-inc-r x (pos n)))))))
  *ℤ-distrib-l x y (neg zero) =
    trans (cong (x *ℤ_) (sym (dec-plus-r y (pos 0))))
      (trans (*ℤ-dec-r x (y +ℤ pos 0))
        (trans (cong (_+ℤ invert x) (*ℤ-distrib-l x y (pos 0)))
          (trans (+ℤ-assoc (x *ℤ y) (x *ℤ pos 0) (invert x))
            (cong ((x *ℤ y) +ℤ_) (sym (*ℤ-dec-r x (pos 0)))))))
  *ℤ-distrib-l x y (neg (suc n)) =
    trans (cong (x *ℤ_) (sym (dec-plus-r y (neg n))))
      (trans (*ℤ-dec-r x (y +ℤ neg n))
        (trans (cong (_+ℤ invert x) (*ℤ-distrib-l x y (neg n)))
          (trans (+ℤ-assoc (x *ℤ y) (x *ℤ neg n) (invert x))
            (cong ((x *ℤ y) +ℤ_) (sym (*ℤ-dec-r x (neg n)))))))

  *ℤ-distrib-r : (x y z : ℤ) → (x +ℤ y) *ℤ z ≡ (x *ℤ z) +ℤ (y *ℤ z)
  *ℤ-distrib-r x y z =
    trans (*ℤ-comm (x +ℤ y) z)
      (trans (*ℤ-distrib-l z x y) (cong₂ _+ℤ_ (*ℤ-comm z x) (*ℤ-comm z y)))

  scale-mult : (m : ℕ) (x y : ℤ) → scale m (x *ℤ y) ≡ x *ℤ scale m y
  scale-mult zero x y = trans (scale-zero (x *ℤ y)) (cong (x *ℤ_) (sym (scale-zero y)))
  scale-mult (suc m) x y =
    trans (scale-suc m (x *ℤ y))
      (trans (cong (_+ℤ (x *ℤ y)) (scale-mult m x y))
        (trans (sym (*ℤ-distrib-l x (scale m y) y)) (cong (x *ℤ_) (sym (scale-suc m y)))))

  *ℤ-assoc : (x y z : ℤ) → (x *ℤ y) *ℤ z ≡ x *ℤ (y *ℤ z)
  *ℤ-assoc x y (pos zero) = refl
  *ℤ-assoc x y (pos (suc m)) = scale-mult m x y
  *ℤ-assoc x y (neg m) =
    trans (cong (scale m) (sym (*ℤ-invert-r x y))) (scale-mult m x (invert y))

  scale-inj : (m : ℕ) {a b : ℤ} → scale m a ≡ scale m b → a ≡ b
  scale-inj m {pos q} {pos q′} eq = cong pos (*-cancel-r m (pos-inj eq))
  scale-inj m {pos q} {neg q′} eq = abort (distinct eq)
  scale-inj m {neg q} {pos q′} eq = abort (distinct (sym eq))
  scale-inj m {neg q} {neg q′} eq = cong neg (*-cancel-r m (cancel-left m (neg-inj eq)))

  *ℤ-cancel-pos : (m : ℕ) {a b : ℤ} → a *ℤ pos (suc m) ≡ b *ℤ pos (suc m) → a ≡ b
  *ℤ-cancel-pos = scale-inj

record ℚ : Set where
  constructor _/_
  field
    num : ℤ
    den-pred : ℕ
open ℚ public

denom : ℚ → ℤ
denom q = pos (suc (den-pred q))

zeroℚ oneℚ : ℚ
zeroℚ = pos 0 / 0
oneℚ = pos 1 / 0

ofℤ : ℤ → ℚ
ofℤ n = n / 0

infix 4 _≈_
_≈_ : ℚ → ℚ → Set
x ≈ y = num x *ℤ denom y ≡ num y *ℤ denom x

≈-refl : (x : ℚ) → x ≈ x
≈-refl x = refl

≈-sym : {x y : ℚ} → x ≈ y → y ≈ x
≈-sym = sym

≈-trans : {x y z : ℚ} → x ≈ y → y ≈ z → x ≈ z
≈-trans {a / d₁} {b / d₂} {c / d₃} xy yz =
  *ℤ-cancel-pos d₂ (trans left-to-mid (trans mid-to-mid2 mid2-to-right))
  where
  p₁ = pos (suc d₁)
  p₂ = pos (suc d₂)
  p₃ = pos (suc d₃)

  left-to-mid : (a *ℤ p₃) *ℤ p₂ ≡ (a *ℤ p₂) *ℤ p₃
  left-to-mid =
    trans (*ℤ-assoc a p₃ p₂) (trans (cong (a *ℤ_) (*ℤ-comm p₃ p₂)) (sym (*ℤ-assoc a p₂ p₃)))

  mid-to-mid2 : (a *ℤ p₂) *ℤ p₃ ≡ (b *ℤ p₃) *ℤ p₁
  mid-to-mid2 =
    trans (cong (_*ℤ p₃) xy)
      (trans (*ℤ-assoc b p₁ p₃) (trans (cong (b *ℤ_) (*ℤ-comm p₁ p₃)) (sym (*ℤ-assoc b p₃ p₁))))

  mid2-to-right : (b *ℤ p₃) *ℤ p₁ ≡ (c *ℤ p₁) *ℤ p₂
  mid2-to-right =
    trans (cong (_*ℤ p₁) yz)
      (trans (*ℤ-assoc c p₂ p₁) (trans (cong (c *ℤ_) (*ℤ-comm p₂ p₁)) (sym (*ℤ-assoc c p₁ p₂))))

negℚ : ℚ → ℚ
negℚ (n / d) = invert n / d

infixl 6 _+ℚ_
_+ℚ_ : ℚ → ℚ → ℚ
(a / d₁) +ℚ (b / d₂) = (a *ℤ pos (suc d₂) +ℤ b *ℤ pos (suc d₁)) / (d₂ + d₁ * suc d₂)

infixl 7 _*ℚ_
_*ℚ_ : ℚ → ℚ → ℚ
(a / d₁) *ℚ (b / d₂) = (a *ℤ b) / (d₂ + d₁ * suc d₂)

negℚ-cong : {x x′ : ℚ} → x ≈ x′ → negℚ x ≈ negℚ x′
negℚ-cong {a / d₁} {b / d₂} p =
  trans (*ℤ-invert-l a (pos (suc d₂)))
    (trans (cong invert p) (sym (*ℤ-invert-l b (pos (suc d₁)))))

+ℚ-cong-l : {x x′ : ℚ} (y : ℚ) → x ≈ x′ → (x +ℚ y) ≈ (x′ +ℚ y)
+ℚ-cong-l {a / d₁} {a′ / d₁′} (b / d₂) p =
  trans (*ℤ-distrib-r (a *ℤ p₂) (b *ℤ p₁) (p₁′ *ℤ p₂))
    (trans (cong₂ _+ℤ_ lhs-left lhs-right)
      (sym (*ℤ-distrib-r (a′ *ℤ p₂) (b *ℤ p₁′) (p₁ *ℤ p₂))))
  where
  p₁ = pos (suc d₁)
  p₁′ = pos (suc d₁′)
  p₂ = pos (suc d₂)

  lhs-left : (a *ℤ p₂) *ℤ (p₁′ *ℤ p₂) ≡ (a′ *ℤ p₂) *ℤ (p₁ *ℤ p₂)
  lhs-left =
    trans (*ℤ-assoc a p₂ (p₁′ *ℤ p₂))
      (trans (cong (a *ℤ_) (trans (sym (*ℤ-assoc p₂ p₁′ p₂)) (trans (cong (_*ℤ p₂) (*ℤ-comm p₂ p₁′)) (*ℤ-assoc p₁′ p₂ p₂))))
        (trans (sym (*ℤ-assoc a p₁′ (p₂ *ℤ p₂)))
          (trans (cong (_*ℤ (p₂ *ℤ p₂)) p)
            (trans (*ℤ-assoc a′ p₁ (p₂ *ℤ p₂))
              (trans (cong (a′ *ℤ_) (trans (*ℤ-comm p₁ (p₂ *ℤ p₂)) (*ℤ-assoc p₂ p₂ p₁)))
                (trans (cong (a′ *ℤ_) (cong (p₂ *ℤ_) (*ℤ-comm p₂ p₁))) (sym (*ℤ-assoc a′ p₂ (p₁ *ℤ p₂)))))))))

  lhs-right : (b *ℤ p₁) *ℤ (p₁′ *ℤ p₂) ≡ (b *ℤ p₁′) *ℤ (p₁ *ℤ p₂)
  lhs-right =
    trans (*ℤ-assoc b p₁ (p₁′ *ℤ p₂))
      (trans (cong (b *ℤ_) (trans (sym (*ℤ-assoc p₁ p₁′ p₂)) (cong (_*ℤ p₂) (*ℤ-comm p₁ p₁′))))
        (trans (cong (b *ℤ_) (*ℤ-assoc p₁′ p₁ p₂)) (sym (*ℤ-assoc b p₁′ (p₁ *ℤ p₂)))))

+ℚ-comm : (x y : ℚ) → (x +ℚ y) ≈ (y +ℚ x)
+ℚ-comm (a / d₁) (b / d₂) =
  cong₂ _*ℤ_ (+ℤ-comm (a *ℤ pos (suc d₂)) (b *ℤ pos (suc d₁)))
    (cong pos (*-comm (suc d₂) (suc d₁)))

+ℚ-cong : {x x′ y y′ : ℚ} → x ≈ x′ → y ≈ y′ → (x +ℚ y) ≈ (x′ +ℚ y′)
+ℚ-cong {x} {x′} {y} {y′} px py =
  ≈-trans (+ℚ-cong-l y px)
    (≈-trans (+ℚ-comm x′ y) (≈-trans (+ℚ-cong-l x′ py) (+ℚ-comm y′ x′)))

*ℚ-cong-l : {x x′ : ℚ} (y : ℚ) → x ≈ x′ → (x *ℚ y) ≈ (x′ *ℚ y)
*ℚ-cong-l {a / d₁} {a′ / d₁′} (b / d₂) p =
  trans (*ℤ-assoc a b (p₁′ *ℤ p₂))
    (trans (cong (a *ℤ_) (trans (sym (*ℤ-assoc b p₁′ p₂)) (cong (_*ℤ p₂) (*ℤ-comm b p₁′))))
      (trans (cong (a *ℤ_) (*ℤ-assoc p₁′ b p₂))
        (trans (sym (*ℤ-assoc a p₁′ (b *ℤ p₂)))
          (trans (cong (_*ℤ (b *ℤ p₂)) p)
            (trans (*ℤ-assoc a′ p₁ (b *ℤ p₂))
              (trans (cong (a′ *ℤ_) (trans (*ℤ-comm p₁ (b *ℤ p₂)) (*ℤ-assoc b p₂ p₁)))
                (trans (cong (a′ *ℤ_) (cong (b *ℤ_) (*ℤ-comm p₂ p₁)))
                  (sym (*ℤ-assoc a′ b (p₁ *ℤ p₂))))))))))
  where
  p₁ = pos (suc d₁)
  p₁′ = pos (suc d₁′)
  p₂ = pos (suc d₂)

*ℚ-comm : (x y : ℚ) → (x *ℚ y) ≈ (y *ℚ x)
*ℚ-comm (a / d₁) (b / d₂) =
  cong₂ _*ℤ_ (*ℤ-comm a b) (cong pos (*-comm (suc d₂) (suc d₁)))

*ℚ-cong : {x x′ y y′ : ℚ} → x ≈ x′ → y ≈ y′ → (x *ℚ y) ≈ (x′ *ℚ y′)
*ℚ-cong {x} {x′} {y} {y′} px py =
  ≈-trans (*ℚ-cong-l y px)
    (≈-trans (*ℚ-comm x′ y) (≈-trans (*ℚ-cong-l x′ py) (*ℚ-comm y′ x′)))

+ℚ-inv-r : (x : ℚ) → (x +ℚ negℚ x) ≈ zeroℚ
+ℚ-inv-r (a / d) =
  trans (cong (_*ℤ pos 1) sum-zero) (sym (*ℤ-zero-l (p *ℤ p)))
  where
  p = pos (suc d)

  sum-zero : a *ℤ p +ℤ invert a *ℤ p ≡ pos 0
  sum-zero =
    trans (cong ((a *ℤ p) +ℤ_) (*ℤ-invert-l a p)) (+ℤ-inv-r (a *ℤ p))

*ℚ-one-r : (x : ℚ) → (x *ℚ oneℚ) ≈ x
*ℚ-one-r (a / d) = cong₂ _*ℤ_ (*ℤ-one-r a) (cong pos (sym (*-one-r (suc d))))

*ℚ-assoc : (x y z : ℚ) → ((x *ℚ y) *ℚ z) ≈ (x *ℚ (y *ℚ z))
*ℚ-assoc (a / d₁) (b / d₂) (c / d₃) =
  cong₂ _*ℤ_ (*ℤ-assoc a b c) (sym (*ℤ-assoc (pos (suc d₁)) (pos (suc d₂)) (pos (suc d₃))))

-- Nonzero rational division.
invℚ : (y : ℚ) → Nonzero (num y) → ℚ
invℚ (pos zero / d) nz = abort (nz refl)
invℚ (pos (suc m) / d) _ = pos (suc d) / m
invℚ (neg m / d) _ = neg d / m

_÷ℚ_ : (x y : ℚ) → Nonzero (num y) → ℚ
_÷ℚ_ x y nz = x *ℚ invℚ y nz

invℚ-right : (y : ℚ) (nz : Nonzero (num y)) → (invℚ y nz *ℚ y) ≈ oneℚ
invℚ-right (pos zero / d) nz = abort (nz refl)
invℚ-right (pos (suc m) / d) _ =
  trans (*ℤ-one-r (pos (suc d) *ℤ pos (suc m)))
    (trans (*ℤ-comm (pos (suc d)) (pos (suc m))) (sym (*ℤ-one-l (pos (suc m) *ℤ pos (suc d)))))
invℚ-right (neg m / d) _ =
  trans (*ℤ-one-r (neg d *ℤ neg m))
    (trans (*ℤ-comm (neg d) (neg m)) (sym (*ℤ-one-l (pos (suc m) *ℤ pos (suc d)))))

div-mul-cancel : (x y : ℚ) (nz : Nonzero (num y)) → ((x ÷ℚ y) nz *ℚ y) ≈ x
div-mul-cancel x y nz =
  ≈-trans (*ℚ-assoc x (invℚ y nz) y)
    (≈-trans (*ℚ-comm x (invℚ y nz *ℚ y))
      (≈-trans (*ℚ-cong-l x (invℚ-right y nz))
        (≈-trans (*ℚ-comm oneℚ x) (*ℚ-one-r x))))
