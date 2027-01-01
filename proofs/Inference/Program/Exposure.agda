{-# OPTIONS --safe --without-K #-}

-- A diagnostic can move an arm ahead of its siblings. Construct
-- the reordered syntax and a permutation witness before looking up
-- any definitions, typing either tree or running a sample.
module Inference.Program.Exposure (Name : Set) where

open import Foundation
open import Inference.Program.Syntax
open Language Name
import Inference.Program.Returns Name as Rtn
import Evidence.Matrix as M

private
  variable
    x t u b : Term
    p r : Pattern
    gs hs : Tests
    bs : Rows

-- A catch-all can use failed unguarded literal tests. Binding the
-- residual value changes its telescope, but not those exclusions.
private
  catch-all : Pattern → Bool
  catch-all wild = true
  catch-all bind = true
  catch-all _ = false

  -- The flag identifies a catch-all. The function places any protected
  -- literal tests and the selected row before the remaining retries.
  Candidate = Bool × (Rows → Rows) × Rows

  protects : Bool → Pattern → Tests → Bool
  protects true (number _) done = true
  protects true (test _) done = true
  protects _ _ _ = false

  insert : Pattern → Tests → Term → Candidate → Candidate
  insert p gs t (b , k , bs) with protects b p gs
  ... | true = b , arm p gs t ∘ k , bs
  ... | false = b , k , arm p gs t bs

  select-body : Rows → Pattern → Tests → Term → Candidate
  select-body bs p gs u = catch-all p , arm p gs u , bs

  expose : Term → Candidate → Term
  expose x (_ , k , bs) = match x (k bs)

-- A focus only permutes written rows. Each adjacent transposition
-- moves a complete pattern, guard sequence and body. In particular
-- no proof of this relation can create a second copy of a retry.
mutual
  data Reordered : Term → Term → Set where
    unchanged : Reordered t t
    under-let : Reordered t u → Reordered (let-in x t) (let-in x u)
    under-match : ∀ {cs} → Permuted bs cs → Reordered (match x bs) (match x cs)

  data Permuted : Rows → Rows → Set where
    same-rows : Permuted bs bs
    keep : ∀ {cs} → Reordered t u → Permuted bs cs →
      Permuted (arm p gs t bs) (arm p gs u cs)
    adjacent : Permuted (arm p gs t (arm r hs b bs)) (arm r hs b (arm p gs t bs))
    compose : ∀ {cs ds} → Permuted bs cs → Permuted cs ds → Permuted bs ds

private
  -- An earlier row can cross the entire protected prefix by adjacent
  -- transpositions, without changing the order of any other rows.
  Cross : (Rows → Rows) → Set
  Cross k = ∀ p gs b bs → Permuted (arm p gs b (k bs)) (k (arm p gs b bs))

  Rebuilds : Rows → Candidate → Set
  Rebuilds bs (_ , k , rest) = Permuted bs (k rest) × Cross k

  restore : ∀ p gs b c → Rebuilds bs c → Rebuilds (arm p gs b bs) (insert p gs b c)
  restore p gs b (flagged , k , rest) (rows , cross) with protects flagged p gs
  ... | true = keep unchanged rows , λ r hs t cs →
    compose adjacent (keep unchanged (cross r hs t cs))
  ... | false = compose (keep unchanged rows) (cross p gs b rest) , cross

  -- Replay the very same adjacent swaps on the original row numbers.
  -- The shape index rules out missing and surplus entries.
  Numbers : Rows → Set
  Numbers end = ⊤
  Numbers (arm _ _ _ bs) = ℕ × Numbers bs

  number-from : ∀ bs → ℕ → Numbers bs
  number-from end i = tt
  number-from (arm _ _ _ bs) i = i , number-from bs (suc i)

  arrange : ∀ {cs} → Permuted bs cs → Numbers bs → Numbers cs
  arrange same-rows xs = xs
  arrange (keep _ h) (x , xs) = x , arrange h xs
  arrange adjacent (x , y , xs) = y , x , xs
  arrange (compose p q) xs = arrange q (arrange p xs)

  numbers : ∀ bs → Numbers bs → List ℕ
  numbers end _ = []
  numbers (arm _ _ _ bs) (x , xs) = x ∷ numbers bs xs

  order : ∀ {cs} → Permuted bs cs → List ℕ
  order {bs} {cs} h = numbers cs (arrange h (number-from bs 0))

-- A path records precisely which written row to expose. It cannot
-- enter the argument of an application or invent a guard.
mutual
  data Focus : ∀ {t} → Rtn.Shape t → Term → Set where
    original : ∀ {s : Rtn.Shape t} → Focus s t
    local : ∀ {s : Rtn.Shape t} → Focus s u → Focus (Rtn.binding {x = x} s) (let-in x u)
    nested : ∀ {s : Rtn.Branches bs} {c} → Pick s c → Focus (Rtn.split {x = x} s) (expose x c)

  data Pick : ∀ {bs} → Rtn.Branches bs → Candidate → Set where
    this : ∀ {s : Rtn.Shape t} {ss : Rtn.Branches bs} → Focus s u →
      Pick (Rtn.row {p = p} {gs = gs} s ss) (select-body bs p gs u)
    later : ∀ {c} {s : Rtn.Shape b} {ss : Rtn.Branches bs} → Pick ss c →
      Pick (Rtn.row {p = r} {gs = hs} s ss) (insert r hs b c)

mutual
  reorders : ∀ {s : Rtn.Shape t} → Focus s u → Reordered t u
  reorders original = unchanged
  reorders (local h) = under-let (reorders h)
  reorders (nested {c = _ , _ , _} h) = under-match (fst (permutation h))

  private
    permutation : ∀ {c} {s : Rtn.Branches bs} → Pick s c → Rebuilds bs c
    permutation (this h) = keep (reorders h) same-rows , λ _ _ _ _ → adjacent
    permutation (later {b = b} {r = r} {hs = hs} {c = c} h) = restore r hs b c (permutation h)

-- Record the original slot and the full permutation at each enclosing
-- match. A local let changes the scope but consumes no row number.
mutual
  path : ∀ {s : Rtn.Shape t} → Focus s u → List (ℕ × List ℕ)
  path original = []
  path (local h) = path h
  path (nested {c = _ , _ , _} h) =
    let i , tail = descend 0 h in (i , order (fst (permutation h))) ∷ tail

  private
    descend : ∀ {c} {s : Rtn.Branches bs} → ℕ → Pick s c → ℕ × List (ℕ × List ℕ)
    descend i (this h) = i , path h
    descend i (later h) = descend (suc i) h

private
  -- The first candidate keeps the first row and its original body.
  -- It is already covered by the proof for the unmodified match.
  after-original : List Candidate → List Candidate
  after-original [] = []
  after-original (_ ∷ cs) = cs

mutual
  variants : ∀ {t} → Rtn.Shape t → List Term
  variants {t} s = t ∷ children s

  private
    children : ∀ {t} → Rtn.Shape t → List Term
    children (Rtn.terminal _) = []
    children (Rtn.binding {x = x} s) = map (let-in x) (children s)
    children (Rtn.split {x = x} ss) = map (expose x) (after-original (arms ss))

    arms : ∀ {bs} → Rtn.Branches bs → List Candidate
    arms Rtn.end′ = []
    arms {bs = arm _ _ _ bs} (Rtn.row {t = t} {p = p} {gs = gs} s ss) =
      map (select-body bs p gs) (variants s) ++ map (insert p gs t) (arms ss)

mutual
  member : ∀ {s : Rtn.Shape t} → Focus s u → At u (variants s)
  member original = here
  member (local {x = x} h) with member h
  ... | here = here
  ... | there k = there (M.mapped (let-in x) k)
  member (nested {s = Rtn.end′} ())
  member (nested {x = x} {s = Rtn.row s ss} h) with picked h
  ... | here = here
  ... | there k = there (M.mapped (expose x) k)

  private
    picked : ∀ {c} {s : Rtn.Branches bs} → Pick s c → At c (arms s)
    picked (this h) = M.prefix (M.mapped (select-body _ _ _) (member h))
    picked {bs = arm _ _ _ bs} (later {b = b} {r = r} {hs = hs} {s = s} h) =
      M.suffix (map (select-body bs r hs) (variants s)) (M.mapped (insert r hs b) (picked h))
