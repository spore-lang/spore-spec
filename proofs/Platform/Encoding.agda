{-# OPTIONS --safe --without-K #-}

module Platform.Encoding where

open import Foundation
open import Arithmetic.Natural using (_≤_; ≤-trans; bottom; rise; below-sum; +-suc; +-zero; +-comm;
                                       block; Division; unique)
open import Agda.Builtin.Nat using (div-helper; mod-helper) renaming (_<_ to _<?_)

-- The input is a sequence of Unicode scalar values after literal parsing.
-- Surrogate code points and values beyond U+10FFFF have no such evidence.
Scalar : ℕ → Set
Scalar n with n <? 55296 | n <? 57344 | n <? 1114112
... | true  | _     | _    = ⊤
... | false | false | true = ⊤
... | _     | _     | _    = ⊥

Valid : List ℕ → Set
Valid [] = ⊤
Valid (n ∷ ns) = Scalar n × Valid ns

Byte : Set
Byte = Σ ℕ (λ b → b ≤ 255)

-- The invariant of the builtin remainder loop bounds the payload even
-- when the scalar was supplied as a neutral variable.
bound : (m n j k : ℕ) → k + j ≡ m → mod-helper k m n j ≤ m
bound m zero j k eq = subst (k ≤_) eq (below-sum k j)
bound m (suc n) zero k eq = bound m n m 0 refl
bound m (suc n) (suc j) k eq = bound m n j (suc k) (trans (sym (+-suc k j)) eq)

-- The two helpers used by the executable equations agree with the
-- quotient and remainder of every Euclidean division on positive widths.
-- j counts remaining payload values until the next carry.
loop : (m n j d r : ℕ) → r + j ≡ m →
       block m (div-helper d m n j) (mod-helper r m n j) ≡ n + block m d r
loop m zero j d r eq = refl
loop m (suc n) zero d r eq =
  trans (loop m n m (suc d) 0 refl)
    (trans (cong (n +_) carry) (+-suc n (block m d r)))
  where
  full : r ≡ m
  full = trans (sym (+-zero r)) eq
  carry : block m (suc d) 0 ≡ suc (block m d r)
  carry = trans (+-zero (suc m + d * suc m))
    (cong suc (trans (+-comm m (d * suc m)) (cong (d * suc m +_) (sym full))))
loop m (suc n) (suc j) d r eq =
  trans (loop m n j d (suc r) (trans (sym (+-suc r j)) eq))
    (trans (cong (n +_) (+-suc (d * suc m) r)) (+-suc n (block m d r)))

arithmetic : (m n : ℕ) (d : Division m n) →
             (div-helper 0 m n m ≡ Division.q d) × (mod-helper 0 m n m ≡ Division.r d)
arithmetic m n d = unique {m} {div-helper 0 m n m} {Division.q d}
  (bound m n m 0 refl) (Division.bound d)
  (trans (loop m n m 0 0 refl) (trans (+-zero n) (sym (Division.equation d))))

shift : (k : ℕ) {x y : ℕ} → x ≤ y → k + x ≤ k + y
shift zero h = h
shift (suc k) h = rise (shift k h)

-- A prefix and a payload of width log₂(m + 1).
pack : (prefix m : ℕ) → prefix + m ≤ 255 → ℕ → Byte
pack prefix m fits n = prefix + mod-helper 0 m n m ,
  ≤-trans (shift prefix (bound m n m 0 refl)) fits

continuation : ℕ → Byte
continuation = pack 128 63 (below-sum 191 64)

high : ℕ → ℕ
high n = div-helper 0 63 n 63

-- UTF-8, with no normalization, terminator or byte-order mark.
encode : ℕ → List Byte
encode n with n <? 128 | n <? 2048 | n <? 65536
... | true  | _     | _    = pack 0 127 (below-sum 127 128) n ∷ []
... | false | true  | _    =
  pack 192 31 (below-sum 223 32) (high n) ∷ continuation n ∷ []
... | false | false | true =
  pack 224 15 (below-sum 239 16) (high (high n)) ∷
  continuation (high n) ∷ continuation n ∷ []
... | false | false | false =
  pack 240 7 (below-sum 247 8) (high (high (high n))) ∷
  continuation (high (high n)) ∷ continuation (high n) ∷ continuation n ∷ []

utf8 : List ℕ → List Byte
utf8 [] = []
utf8 (n ∷ ns) = encode n ++ utf8 ns

-- Spore's private pack checks byte_range before introducing the
-- refinement. Inputs are nonnegative, so the remaining guard is b < 256.
guard : ℕ → ℕ
guard b with b <? 256
... | true = b
... | false = 0

below : ∀ {b m} → b ≤ m → (b <? suc m) ≡ true
below bottom = refl
below (rise p) = below p

inside : ∀ {b} → b ≤ 255 → guard b ≡ b
inside {b} p rewrite below p = refl

checked : ℕ → ℕ → ℕ → ℕ
checked base m n = guard (base + mod-helper 0 m n m)

-- No fallback byte is emitted for any payload size used by the library.
checked-pack : (base m : ℕ) (fits : base + m ≤ 255) (n : ℕ) →
               checked base m n ≡ fst (pack base m fits n)
checked-pack base m fits n = inside (snd (pack base m fits n))

-- Direct model of encode_scalar with an existing tail. This differs
-- structurally from the independent concatenating specification above.
emit : ℕ → List ℕ → List ℕ
emit n tail with n <? 128 | n <? 2048 | n <? 65536
... | true  | _     | _    = checked 0 127 n ∷ tail
... | false | true  | _    = checked 192 31 (high n) ∷ checked 128 63 n ∷ tail
... | false | false | true = checked 224 15 (high (high n)) ∷
  checked 128 63 (high n) ∷ checked 128 63 n ∷ tail
... | false | false | false = checked 240 7 (high (high (high n))) ∷
  checked 128 63 (high (high n)) ∷ checked 128 63 (high n) ∷ checked 128 63 n ∷ tail

emits : (n : ℕ) (tail : List Byte) →
        emit n (map fst tail) ≡ map fst (encode n ++ tail)
emits n tail with n <? 128 | n <? 2048 | n <? 65536
... | true  | _     | _    = cong₂ _∷_ (checked-pack 0 127 (below-sum 127 128) n) refl
... | false | true  | _    =
  cong₂ _∷_ (checked-pack 192 31 (below-sum 223 32) (high n))
    (cong₂ _∷_ (checked-pack 128 63 (below-sum 191 64) n) refl)
... | false | false | true =
  cong₂ _∷_ (checked-pack 224 15 (below-sum 239 16) (high (high n)))
    (cong₂ _∷_ (checked-pack 128 63 (below-sum 191 64) (high n))
      (cong₂ _∷_ (checked-pack 128 63 (below-sum 191 64) n) refl))
... | false | false | false =
  cong₂ _∷_ (checked-pack 240 7 (below-sum 247 8) (high (high (high n))))
    (cong₂ _∷_ (checked-pack 128 63 (below-sum 191 64) (high (high n)))
      (cong₂ _∷_ (checked-pack 128 63 (below-sum 191 64) (high n))
        (cong₂ _∷_ (checked-pack 128 63 (below-sum 191 64) n) refl)))

library : List ℕ → List ℕ
library [] = []
library (n ∷ ns) = emit n (library ns)

fold-correct : (xs : List ℕ) → library xs ≡ map fst (utf8 xs)
fold-correct [] = refl
fold-correct (n ∷ ns) = trans (cong (emit n) (fold-correct ns)) (emits n (utf8 ns))

-- A backend may optimize scalar iteration if it agrees on exactly the
-- original sequence. This is the remaining trust assumption about text.
scalar-contract : ∀ {i} {Text : Set i} (original iterate : Text → List ℕ) →
                  ((s : Text) → iterate s ≡ original s) →
                  (s : Text) → library (iterate s) ≡ map fst (utf8 (original s))
scalar-contract original iterate correct s =
  trans (cong library (correct s)) (fold-correct (original s))

-- Supplying a function with the right type does not certify its behavior.
-- Only a provider satisfying the equations can justify a portable claim.
Provider = List ℕ → List Byte

Contract : Provider → Set
Contract f = (xs : List ℕ) → Valid xs → map fst (f xs) ≡ map fst (utf8 xs)

coherent : {f g : Provider} → Contract f → Contract g →
           (xs : List ℕ) → Valid xs → map fst (f xs) ≡ map fst (g xs)
coherent f g xs ok = trans (f xs ok) (sym (g xs ok))

range-insufficient : ¬ Contract (λ _ → [])
range-insufficient claimed with claimed (65 ∷ []) (tt , tt)
... | ()

-- Replay checks the complete byte stream and discharges validity of each
-- scalar separately. No claim is made about inputs not observed in Rust.
Observed : List ℕ → List ℕ → Set
Observed xs bytes = Valid xs × (map fst (utf8 xs) ≡ bytes)

agrees : ∀ {xs bytes} → Observed xs bytes → {f : Provider} → Contract f →
         map fst (f xs) ≡ bytes
agrees {xs} (valid , eq) contract = trans (contract xs valid) eq

-- Compare the scalar primitive and the checked library separately. A
-- compensating error in the second stage cannot mask a wrong traversal.
Checked : List ℕ → List ℕ → List ℕ → Set
Checked expected scalars bytes =
  (expected ≡ scalars) × Observed expected bytes × (library scalars ≡ bytes)

verify : ∀ {expected scalars bytes} → Valid expected → expected ≡ scalars →
         map fst (utf8 expected) ≡ bytes → Checked expected scalars bytes
verify {expected} valid refl eq = refl , (valid , eq) , trans (fold-correct expected) eq
