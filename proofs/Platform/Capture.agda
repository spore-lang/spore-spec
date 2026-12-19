{-# OPTIONS --safe --without-K #-}

module Platform.Capture where

open import Foundation
open import Arithmetic.Natural using (_≤_; _<_; bottom; rise)
open import Platform.Encoding using (Byte)

Bytes : Set
Bytes = List Byte

record Prefix : Set where
  constructor saved
  field
    kept : Bytes
    truncated : Bool

open Prefix public

prepend : Byte → Prefix → Prefix
prepend x (saved xs flag) = saved (x ∷ xs) flag

retain : ℕ → Bytes → Prefix
retain n [] = saved [] false
retain zero (x ∷ xs) = saved [] true
retain (suc n) (x ∷ xs) = prepend x (retain n xs)

discarded : ℕ → Bytes → Bytes
discarded n [] = []
discarded zero xs = xs
discarded (suc n) (x ∷ xs) = discarded n xs

-- An exact prefix, including binary data, with an independent channel
-- for whether the end of the physical pipe was actually observed.
record Pipe : Set where
  constructor pipe
  field
    content : Prefix
    eof : Bool

open Pipe public

bounded : (n : ℕ) (xs : Bytes) → length (kept (retain n xs)) ≤ n
bounded n [] = bottom
bounded zero (x ∷ xs) = bottom
bounded (suc n) (x ∷ xs) = rise (bounded n xs)

in-order : (n : ℕ) (xs : Bytes) → kept (retain n xs) ++ discarded n xs ≡ xs
in-order n [] = refl
in-order zero (x ∷ xs) = refl
in-order (suc n) (x ∷ xs) = cong (x ∷_) (in-order n xs)

fits : ∀ {n} (xs : Bytes) → length xs ≤ n → retain n xs ≡ saved xs false
fits [] p = refl
fits {suc n} (x ∷ xs) (rise p) = cong (prepend x) (fits xs p)

overflow : ∀ {n} (xs : Bytes) → n < length xs →
           (length (kept (retain n xs)) ≡ n) × (truncated (retain n xs) ≡ true)
overflow {zero} (x ∷ xs) p = refl , refl
overflow {suc n} (x ∷ xs) (rise p) with overflow xs p
... | size , flag = cong suc size , flag

lost-byte : (n : ℕ) (xs : Bytes) → truncated (retain n xs) ≡ true → n < length xs
lost-byte n [] ()
lost-byte zero (x ∷ xs) eq = rise bottom
lost-byte (suc n) (x ∷ xs) eq = rise (lost-byte n xs eq)

-- Extend a saved prefix by a new chunk. Bytes already discarded never
-- have to be stored or examined again.
append : ℕ → Prefix → Bytes → Prefix
append n (saved xs true) ys = saved xs true
append n (saved xs false) ys = retain n (xs ++ ys)

append-prepend : (n : ℕ) (x : Byte) (p : Prefix) (ys : Bytes) →
                 append (suc n) (prepend x p) ys ≡ prepend x (append n p ys)
append-prepend n x (saved xs true) ys = refl
append-prepend n x (saved xs false) ys = refl

extend : (n : ℕ) (xs ys : Bytes) → append n (retain n xs) ys ≡ retain n (xs ++ ys)
extend n [] ys = refl
extend zero (x ∷ xs) ys = refl
extend (suc n) (x ∷ xs) ys =
  trans (append-prepend n x (retain n xs) ys) (cong (prepend x) (extend n xs ys))

feed : ℕ → Prefix → List Bytes → Prefix
feed n p [] = p
feed n p (chunk ∷ rest) = feed n (append n p chunk) rest

flatten : List Bytes → Bytes
flatten [] = []
flatten (chunk ∷ rest) = chunk ++ flatten rest

-- Arbitrary chunk boundaries, including empty chunks, yield exactly
-- the same bytes and truncation flag as a single read.
chunked : (n : ℕ) (xs : Bytes) (chunks : List Bytes) →
          feed n (retain n xs) chunks ≡ retain n (xs ++ flatten chunks)
chunked n xs [] = sym (cong (retain n) (++-unit xs))
chunked n xs (y ∷ ys) rewrite extend n xs y =
  trans (chunked n (xs ++ y) ys) (cong (retain n) (++-assoc xs y (flatten ys)))

observe : ℕ → List Bytes → Bool → Pipe
observe n chunks ended = pipe (feed n (saved [] false) chunks) ended

channel : (n : ℕ) (chunks : List Bytes) (ended : Bool) →
          observe n chunks ended ≡ pipe (retain n (flatten chunks)) ended
channel n chunks ended = cong (λ p → pipe p ended) (chunked n [] chunks)

-- End of input is orthogonal to truncation. This theorem does not
-- postulate that an OS pipe eventually delivers its EOF.
same-bytes : (n : ℕ) (chunks : List Bytes) →
             content (observe n chunks true) ≡ content (observe n chunks false)
same-bytes n chunks = refl
