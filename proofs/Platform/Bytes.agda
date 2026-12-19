{-# OPTIONS --safe --without-K #-}

module Platform.Bytes where

open import Foundation
open import Arithmetic.Natural using (_≤_; bottom; rise; unrise; ≤-refl; ≤-trans; strict)
open import Platform.Encoding using (Byte; utf8; library; fold-correct)

-- A native byte buffer carries its length. There is no sentinel, text
-- conversion or requirement that the payload be a Unicode string.
data Octets : ℕ → Set where
  nil : Octets 0
  cons : ∀ {n} → Byte → Octets n → Octets (suc n)

Buffer : Set
Buffer = Σ ℕ Octets

pack : List Byte → Buffer
pack [] = 0 , nil
pack (b ∷ bs) = suc (fst (pack bs)) , cons b (snd (pack bs))

unpack : Buffer → List Byte
unpack (zero , nil) = []
unpack (suc n , cons b rest) = b ∷ unpack (n , rest)

list-roundtrip : (bs : List Byte) → unpack (pack bs) ≡ bs
list-roundtrip [] = refl
list-roundtrip (b ∷ bs) = cong (b ∷_) (list-roundtrip bs)

buffer-roundtrip : (buf : Buffer) → pack (unpack buf) ≡ buf
buffer-roundtrip (zero , nil) = refl
buffer-roundtrip (suc n , cons b rest) =
  cong (λ buf → suc (fst buf) , cons b (snd buf)) (buffer-roundtrip (n , rest))

size : (bs : List Byte) → fst (pack bs) ≡ length bs
size [] = refl
size (b ∷ bs) = cong suc (size bs)

-- A receiver that starts from raw mathematical naturals must check
-- each element. The vector represents success, including an empty input.
fits? : (b m : ℕ) → Dec (b ≤ m)
fits? zero m = yes bottom
fits? (suc b) zero = no λ ()
fits? (suc b) (suc m) with fits? b m
... | yes p = yes (rise p)
... | no neq = no (neq ∘ unrise)

Encodes : List ℕ → Set
Encodes ns = Σ Buffer λ buf → map fst (unpack buf) ≡ ns

element : ∀ {b bs} → At b (map fst (unpack bs)) → b ≤ 255
element {bs = zero , nil} ()
element {bs = suc n , cons b rest} here = snd b
element {bs = suc n , cons b rest} (there p) = element {bs = n , rest} p

reject : ∀ {n ns} → At n ns → 256 ≤ n → ¬ Encodes ns
reject {n} at large (buf , eq) =
  strict (≤-trans large (element {bs = buf} (subst (At n) (sym eq) at)))

check : (ns : List ℕ) → Dec (Encodes ns)
check [] = yes ((0 , nil) , refl)
check (n ∷ ns) with fits? n 255 | check ns
... | yes p | yes ((k , rest) , eq) =
  yes ((suc k , cons (n , p) rest) , cong (n ∷_) eq)
... | no bad | _ = no λ { (buf , eq) → bad (element {bs = buf} (subst (At n) (sym eq) here)) }
... | _ | no missing = no (missing ∘ tail)
  where
  tail : Encodes (n ∷ ns) → Encodes ns
  tail ((suc k , cons b rest) , refl) = (k , rest) , refl

verbatim : Encodes (0 ∷ 255 ∷ 65 ∷ [])
verbatim = (3 , cons (0 , bottom) (cons (255 , ≤-refl _) (cons (65 , small) nil))) , refl
  where
  small : 65 ≤ 255
  small = Arithmetic.Natural.below-sum 65 190

too-large : ¬ Encodes (0 ∷ 256 ∷ [])
too-large = reject (there here) (≤-refl 256)

-- Only the explicit text path composes with UTF-8. The raw transport
-- above is also an isomorphism on non-textual payloads.
encoded : (xs : List ℕ) → map fst (unpack (pack (utf8 xs))) ≡ library xs
encoded xs = trans (cong (map fst) (list-roundtrip (utf8 xs))) (sym (fold-correct xs))
