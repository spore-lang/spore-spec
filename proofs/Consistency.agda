{-# OPTIONS --safe --without-K --two-level #-}

module Consistency where

open import Syntax
open import Model using (Env; ⊥; sound; transport; inverse)
open import Agda.Builtin.Unit using (tt)

-- An open contradiction is possible only in a context without an environment.
refute : Tm Γ Empty → Env Γ → ⊥
refute = sound

consistency : Tm ε Empty → ⊥
consistency t = refute t tt

-- Universe elimination must not identify the empty and unit types.
distinct-types : Tm ε (Id (code Empty) (code Unit)) → ⊥
distinct-types p = transport (inverse (sound p tt)) tt

distinct-numerals : Tm ε (Id zero (suc zero)) → ⊥
distinct-numerals p with sound p tt
... | ()
