{-# OPTIONS --safe --without-K #-}

-- Concrete syntax for the independent reader. Split the original
-- characters here, before either name resolution or call projection.
-- A punctuation character always ends a word. In particular ignoring
-- whitespace cannot turn two adjacent names into a single identifier.
module Inference.Program.SourceTokens where

open import Foundation
open import Evidence.Decision using (Choice; hit; miss)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.String public using (String)
open import Agda.Builtin.String using (primStringToList; primStringFromList)
  renaming (primStringEquality to _is_)
open import Agda.Builtin.Nat using () renaming (_<_ to _below_; _==_ to _equals_)

private
  variable A B : Set

Words = List String

private
  in-range : ℕ → ℕ → ℕ → Bool
  in-range lo hi x with x below lo
  ... | true = false
  ... | false = x below hi

  lower = in-range 97 123
  upper = in-range 65 91

  spelling : Char → Bool
  spelling '_' = true
  spelling c with primCharToNat c
  ... | n with lower n | upper n
  ...   | false | false = in-range 48 58 n
  ...   | _ | _ = true

  push : List Char → Words → Words
  push [] ts = ts
  push cs ts = primStringFromList cs ∷ ts

  scan : List Char → List Char → Words
  scan w [] = push w []
  scan w ('@' ∷ '<' ∷ cs) = push w ("@<" ∷ scan [] cs)
  scan w ('-' ∷ '>' ∷ cs) = push w ("->" ∷ scan [] cs)
  scan w ('=' ∷ '>' ∷ cs) = push w ("=>" ∷ scan [] cs)
  scan w ('.' ∷ '.' ∷ '.' ∷ cs) = push w ("..." ∷ scan [] cs)
  scan w (' ' ∷ cs) = push w (scan [] cs)
  scan w ('\n' ∷ cs) = push w (scan [] cs)
  scan w ('\r' ∷ cs) = push w (scan [] cs)
  scan w ('\t' ∷ cs) = push w (scan [] cs)
  scan w (c ∷ cs) with spelling c
  ... | true = scan (w ++ (c ∷ [])) cs
  ... | false = push w (primStringFromList (c ∷ []) ∷ scan [] cs)

tokens : String → Words
tokens s = scan [] (primStringToList s)

_≟_ : String → String → Bool
_≟_ = _is_
infix 4 _≟_

contains : Words → String → Bool
contains [] s = false
contains (x ∷ xs) s with x ≟ s
... | true = true
... | false = contains xs s

Parser : Set → Set
Parser A = Words → Choice (A × Words)

return : A → Parser A
return x ts = hit (x , ts)

fail : Parser A
fail _ = miss

infixl 1 _>>=_ _>>_

_>>=_ : Parser A → (A → Parser B) → Parser B
(p >>= f) ts with p ts
... | hit (x , rest) = f x rest
... | miss = miss

_>>_ : Parser A → Parser B → Parser B
p >> q = p >>= λ _ → q

given : Choice A → Parser A
given miss = fail
given (hit x) = return x

check : Bool → Parser ⊤
check true = return tt
check false = fail

same-size : ℕ → ℕ → Parser ⊤
same-size n m = check (n equals m)

pop : Parser String
pop [] = miss
pop (x ∷ ts) = hit (x , ts)

ahead : String → Parser Bool
ahead s [] = return false []
ahead s (x ∷ ts) = return (x ≟ s) (x ∷ ts)

expect : String → Parser ⊤
expect s = pop >>= λ x → check (x ≟ s)

sequence : Words → Parser ⊤
sequence [] = return tt
sequence (s ∷ ss) = expect s >> sequence ss

phrase : String → Parser ⊤
phrase t = sequence (tokens t)

private
  initial : (ℕ → Bool) → List Char → Bool
  initial p [] = false
  initial p (c ∷ _) = p (primCharToNat c)

  name : (ℕ → Bool) → Words → Parser String
  name p used = do
    x ← pop
    check (initial p (primStringToList x))
    false ← return (contains used x) where true → fail
    return x

-- Only lower-case locals and upper-case family parameters are in
-- this fragment. Keywords and the predefined names remain reserved.
local : Words → Parser String
local ns = name lower (tokens "await else field fn if import let match method module property static type when cases pub true false" ++ ns)

family : Words → Parser String
family ns = name upper (tokens "List Int Bool Type Option" ++ ns)

position : String → Words → Choice ℕ
position _ [] = miss
position s (x ∷ xs) with s ≟ x
... | true = hit zero
... | false with position s xs
...   | hit i = hit (suc i)
...   | miss = miss

-- The bound only controls recognition. It never grants a derivation
-- when the input runs out, or when unconsumed characters remain.
complete : (ℕ → Parser A) → String → Choice A
complete read s with tokens s
... | ts with read (length ts) ts
...   | hit (a , []) = hit a
...   | _ = miss
