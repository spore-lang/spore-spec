{-# OPTIONS --safe --without-K #-}

module Platform.Encoding where

open import Foundation
open import Arithmetic.Natural using (_≤_; ≤-trans; ≤-refl; rise; below-sum; +-suc)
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
