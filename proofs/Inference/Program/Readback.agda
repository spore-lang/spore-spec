{-# OPTIONS --safe --without-K #-}

-- A prefix code for observable machine data. Int locals retain the
-- existing numbering of the caller. Functions have no first-order
-- code: to compare them we must first supply arguments.
open import Inference.Program.Syntax

module Inference.Program.Readback (Name : Set) where

open import Foundation
open Language Name
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? public using (Code; ref; _∙_; inj)

private
  _>>=_ = then-match

  keys : List ℤ → Code
  keys [] = ref 0
  keys (pos i ∷ xs) = ref 1 ∙ ref i ∙ keys xs
  keys (neg i ∷ xs) = ref 2 ∙ ref i ∙ keys xs

  unkeys : Code → List ℤ
  unkeys (ref 1 ∙ ref i ∙ xs) = pos i ∷ unkeys xs
  unkeys (ref 2 ∙ ref i ∙ xs) = neg i ∷ unkeys xs
  unkeys _ = []

  inverse : ∀ xs → unkeys (keys xs) ≡ xs
  inverse [] = refl
  inverse (pos i ∷ xs) = cong (pos i ∷_) (inverse xs)
  inverse (neg i ∷ xs) = cong (neg i ∷_) (inverse xs)

read : Value → Choice Code
read (neutral i) = hit (ref (5 + i))
read (other xs i) = hit (ref 5 ∙ ref i ∙ keys xs)
read (lit (pos i)) = hit (ref 1 ∙ ref i)
read (lit (neg i)) = hit (ref 2 ∙ ref i)
read (flag false) = hit (ref 0)
read (flag true) = hit (ref 1)
read one = hit (ref 2)
read none = hit (ref 3)
read (pack k x y) = do
  a ← read x
  b ← read y
  hit (pair-tag k ∙ a ∙ b)
  where
  pair-tag : Pair → Code
  pair-tag item = ref 0
  pair-tag tuple = ref 1
read (wrap s x) = do
  a ← read x
  hit (side-tag s ∙ a)
  where
  side-tag : Side → Code
  side-tag left = ref 3
  side-tag right = ref 4
read (global _) = miss
read (closure _ _) = miss

-- Retraction is only used on codes returned by read.
private
  decode : Code → Value
  decode (ref (suc (suc (suc (suc (suc i)))))) = neutral i
  decode (ref 5 ∙ ref i ∙ xs) = other (unkeys xs) i
  decode (ref 1 ∙ ref i) = lit (pos i)
  decode (ref 2 ∙ ref i) = lit (neg i)
  decode (ref 0) = flag false
  decode (ref 1) = flag true
  decode (ref 2) = one
  decode (ref 3) = none
  decode (ref 0 ∙ a ∙ b) = pack item (decode a) (decode b)
  decode (ref 1 ∙ a ∙ b) = pack tuple (decode a) (decode b)
  decode (ref 3 ∙ a) = wrap left (decode a)
  decode (ref 4 ∙ a) = wrap right (decode a)
  decode _ = one

  impossible : ∀ {a} → ¬ (miss ≡ hit {X = Code} a)
  impossible ()

  retract : ∀ x {c} → read x ≡ hit c → decode c ≡ x
  retract (neutral _) refl = refl
  retract (other xs i) refl = cong (λ ys → other ys i) (inverse xs)
  retract (lit (pos _)) refl = refl
  retract (lit (neg _)) refl = refl
  retract (flag false) refl = refl
  retract (flag true) refl = refl
  retract one refl = refl
  retract none refl = refl
  retract (pack k x y) p with read x in l | read y in r
  ... | miss | _ = abort (impossible p)
  ... | hit _ | miss = abort (impossible p)
  ... | hit a | hit b with k | p
  ...   | item | refl = cong₂ (pack item) (retract x l) (retract y r)
  ...   | tuple | refl = cong₂ (pack tuple) (retract x l) (retract y r)
  retract (wrap s x) p with read x in l
  ... | miss = abort (impossible p)
  ... | hit a with s | p
  ...   | left | refl = cong (wrap left) (retract x l)
  ...   | right | refl = cong (wrap right) (retract x l)

faithful : ∀ {x y c d} → read x ≡ hit c → read y ≡ hit d → c ≡ d → x ≡ y
faithful {x} {y} p q refl = trans (sym (retract x p)) (retract y q)

Data : Value → Set
Data x = Σ Code λ a → read x ≡ hit a

two : ∀ k {x y} → Data x → Data y → Data (pack k x y)
two k (a , p) (b , q) rewrite p | q = _ , refl

one-side : ∀ s {x} → Data x → Data (wrap s x)
one-side s (a , p) rewrite p = _ , refl

parts : ∀ {k x y} → Data (pack k x y) → Data x × Data y
parts {k} {x} {y} (a , p) with read x in l | read y in r
... | miss | _ = abort (impossible p)
... | hit _ | miss = abort (impossible p)
... | hit _ | hit _ = (_ , refl) , (_ , refl)

payload : ∀ {s x} → Data (wrap s x) → Data x
payload {s} {x} (a , p) with read x in l
... | miss = abort (impossible p)
... | hit _ = _ , refl

open import Inference.Program.Match Name using (module Change; restrict)
import Evidence.Matrix as M

private
  residual : ∀ xs x → Data (restrict xs x)
  residual xs (lit (pos i)) with M.present (pos i) xs
  ... | yes _ = _ , refl
  ... | no _ = _ , refl
  residual xs (lit (neg i)) with M.present (neg i) xs
  ... | yes _ = _ , refl
  ... | no _ = _ , refl
  residual _ (neutral _) = _ , refl
  residual _ (other _ _) = _ , refl
  residual _ (flag _) = _ , refl
  residual _ one = _ , refl
  residual _ none = _ , refl
  residual _ (pack _ _ _) = _ , refl
  residual _ (wrap _ _) = _ , refl
  residual _ (global _) = _ , refl
  residual _ (closure _ _) = _ , refl

substitute : ∀ σ → (∀ i → Data (σ i)) → ∀ x → Data x → Data (Change.val σ x)
substitute σ h (neutral i) d = h i
substitute σ h (other xs i) d = residual xs (σ i)
substitute σ h (lit _) d = d
substitute σ h (flag _) d = d
substitute σ h one d = d
substitute σ h none d = d
substitute σ h (pack k x y) d = let p , q = parts {k} {x} {y} d in
  two k {Change.val σ x} {Change.val σ y} (substitute σ h x p) (substitute σ h y q)
substitute σ h (wrap s x) d = one-side s {Change.val σ x} (substitute σ h x (payload {s} {x} d))
substitute _ _ (closure _ _) (_ , ())
substitute _ _ (global _) (_ , ())
