{-# OPTIONS --safe --without-K #-}

-- Only the calling row's original data, fields and operations can
-- occur in recursive arguments. The fresh telescope of a type family
-- or callback starts at zero. Captures keep their caller positions.
open import Inference.Program.SourceTelescope using (Head)
import Inference.Program.SourceData as D

module Inference.Program.SourceArguments (h : Head) (bs : D.Bindings) where

open import Foundation
open import Inference.Program.SourceTokens
import Inference.Program.Operands as O
import Inference.Program.SourceOperands as E
open Head h

expressions : Words → E.Scope
expressions ys = E.scope "n" fields ys functions

end : String → Parser ⊤
end t = ahead "," >>= close
  where
  close : Bool → Parser ⊤
  close true = expect "," >> expect t
  close false = expect t

private
  -- With a constant pullback the leading formal does not appear in
  -- the body. References to n in the body are to the caller's index.
  bound : ℕ → Words → Parser Words
  bound zero _ = expect ")" >> return []
  bound (suc n) ns = do
    expect ","
    x ← local ns
    xs ← bound n (x ∷ ns)
    return (x ∷ xs)

  abstraction : ℕ → Parser E.Scope
  abstraction n = do
    parens ← ahead "("
    xs ← binders parens
    expect "=>"
    return (E.scope "n" xs fields functions)
    where
    ns = D.bound bs ++ reserved
    binders : Bool → Parser Words
    binders true = do
      expect "("
      i ← local ns
      bound n (i ∷ ns)
    binders false = same-size n 0 >> local ns >> return []

  named : Words → Parser ⊤
  named [] = fail
  named (g ∷ []) = expect g
  named (g ∷ gs@(_ ∷ _)) = expect g >> expect "," >> named gs

  computed : ℕ → ℕ → Words → Parser (List O.FamilyBody)
  computed k i [] = return []
  computed k i (g ∷ gs) = do
    let n = O.arity-of signature i
    γ ← abstraction n
    expect g
    ts ← E.indices γ k
    same-size (length ts) n
    rest ← more gs
    return (O.computed ts ∷ rest)
    where
    more : Words → Parser (List O.FamilyBody)
    more [] = return []
    more rest@(_ ∷ _) = expect "," >> computed k (suc i) rest

  families : ℕ → Words → Parser (O.Families × Bool)
  families _ [] = fail
  families k gs@(g ∷ _) = ahead g >>= read
    where
    read : Bool → Parser (O.Families × Bool)
    read true = named gs >> return (O.retain , false)
    read false = do
      fs ← computed k 0 gs
      return (O.redirect O.constant fs , true)

  actuals : ℕ → Words → Parser (List O.Expr)
  actuals k [] = return []
  actuals k (_ ∷ xs) = do
    expect ","
    v ← E.plain (expressions []) k
    vs ← actuals k xs
    return (v ∷ vs)

  callback : ℕ → Bool → O.Operation → Bool → Parser O.Body
  callback k true f true = do
    γ ← abstraction (O.arity f)
    t ← E.plain γ k
    return (O.lambda t)
  callback k false f true = fail
  callback k _ _ false = do
    x ← pop
    i ← given (position x functions)
    return (O.ref i)

  callbacks : ℕ → Bool → List O.Operation → Parser (List O.Body)
  callbacks k redirect [] = return []
  callbacks k redirect (f ∷ fs) = do
    expect ","
    q ← ahead "(" >>= callback k redirect f
    qs ← callbacks k redirect fs
    return (q ∷ qs)

after-name : ℕ → Parser E.Request
after-name k = do
  expect "["
  m , redirect ← families k names
  phrase "] ("
  ts ← D.arguments columns bs redirect
  xs ← actuals k fields
  fs ← callbacks k redirect (O.operations signature)
  end ")"
  return (E.call ts (O.supply m xs fs))

request : ℕ → Parser E.Request
request k = expect owner >> after-name k
