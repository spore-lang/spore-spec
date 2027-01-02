{-# OPTIONS --safe --without-K #-}

-- Decide equality of residual machine states, including delayed
-- branches, closures, binders and the entire evaluation context.
-- This is syntactic equality. No functions of the metalanguage are
-- compared. The only parameter is equality of the program's names.
open import Foundation
open import Data.Decision using (Eq)
open import Inference.Program.Syntax

module Inference.Program.StateEquality {Name : Set} (D : Language.Program Name)
    (name? : Eq Name) where

open Language Name
open import Inference.Program.Machine D
open import Evidence.Decision using (Witness; nat?; integer?)

private
  variable
    A B : Set
    a : A

  -- Testing a constructor requires only its own case. Its view
  -- recovers all fields and an equation rebuilding the inspected
  -- value. Success on the original arguments proves both injectivity
  -- at this value and disjointness from every failed view.
  Test : A → Set
  Test {A} x = (y : A) → Dec (x ≡ y)

  Fields : {P : A → Set} → A → Choice (Σ A P) → Set
  Fields x miss = ⊥
  Fields x (hit (y , _)) = x ≡ y

  split : (f : A → B) {x : A} → Test x →
    (view : (y : B) → Choice (Σ A λ z → f z ≡ y)) → Fields x (view (f x)) → Test (f x)
  split f {x} eq view self y with view y | force y
    where
    force : ∀ y → f x ≡ y → Fields x (view y)
    force _ refl = self
  ... | miss | h = no h
  ... | hit (z , p) | h with eq z
  ...   | yes e = yes (trans (cong f e) p)
  ...   | no ne = no (ne ∘ h)

  atom : (view : ∀ y → Choice (a ≡ y)) → Witness (view a) → Test a
  atom {a = a} view self y with view y | subst (λ z → Witness (view z)) {x = a} {y = y}
  ... | hit p | _ = yes p
  ... | miss | h = no λ e → h e self

  infixr 5 _and′_
  _and′_ : {x : A} {y : B} → Test x → Test y → Test {A × B} (x , y)
  (p and′ q) (x , y) with p x | q y
  ... | yes u | yes v = yes (cong₂ _,_ u v)
  ... | no ne | _ = no (ne ∘ cong fst)
  ... | _ | no ne = no (ne ∘ cong snd)

  nil? : Test {List A} []
  nil? = atom (λ { [] → hit refl ; _ → miss }) tt

  cons? : ∀ {x : A} {xs} → Test x → Test xs → Test (x ∷ xs)
  cons? p q = split (λ (x , xs) → x ∷ xs) (p and′ q)
    (λ { (x ∷ xs) → hit ((x , xs) , refl) ; _ → miss }) refl

  list? : Eq A → Eq (List A)
  list? eq [] = nil?
  list? eq (x ∷ xs) = cons? (eq x) (list? eq xs)

  self : ∀ t → type-equal t t ≡ hit refl
  self int = refl
  self bool = refl
  self unit = refl
  self (list a) rewrite self a = refl
  self (product a b) rewrite self a | self b = refl
  self (sum a b) rewrite self a | self b = refl
  self (tree a i) rewrite self a | self i = refl
  self (a ⇒ b) rewrite self a | self b = refl

  type? : Eq Ty
  type? a = atom (type-equal a) (subst Witness (sym (self a)) tt)

  bool? : Eq Bool
  bool? true = atom (λ { true → hit refl ; _ → miss }) tt
  bool? false = atom (λ { false → hit refl ; _ → miss }) tt

  side? : Eq Side
  side? left = atom (λ { left → hit refl ; _ → miss }) tt
  side? right = atom (λ { right → hit refl ; _ → miss }) tt

  pair? : Eq Pair
  pair? item = atom (λ { item → hit refl ; _ → miss }) tt
  pair? tuple = atom (λ { tuple → hit refl ; _ → miss }) tt

  order? : Eq FieldOrder
  order? direct-order = atom (λ { direct-order → hit refl ; _ → miss }) tt
  order? reverse-order = atom (λ { reverse-order → hit refl ; _ → miss }) tt
  order? (further k) = split further (order? k) (λ { (further i) → hit (i , refl) ; _ → miss }) refl

  pattern? : Eq Pattern
  pattern? (discard b) = split discard (bool? b) (λ { (discard v) → hit (v , refl) ; _ → miss }) refl
  pattern? bind = atom (λ { bind → hit refl ; _ → miss }) tt
  pattern? empty = atom (λ { empty → hit refl ; _ → miss }) tt
  pattern? (number i) = split number (integer? i) (λ { (number j) → hit (j , refl) ; _ → miss }) refl
  pattern? (test b) = split test (bool? b) (λ { (test v) → hit (v , refl) ; _ → miss }) refl
  pattern? (annotated a p) = split (λ (t , q) → annotated t q) (type? a and′ pattern? p)
    (λ { (annotated t q) → hit ((t , q) , refl) ; _ → miss }) refl
  pattern? (tag s p) = split (λ (t , q) → tag t q) (side? s and′ pattern? p)
    (λ { (tag t q) → hit ((t , q) , refl) ; _ → miss }) refl
  pattern? (ordered i k p q) = split (λ (j , c , u , v) → ordered j c u v)
    (order? i and′ pair? k and′ pattern? p and′ pattern? q)
    (λ { (ordered j c u v) → hit ((j , c , u , v) , refl) ; _ → miss }) refl

  mutual
    term? : Eq Term
    term? (var i) = split var (nat? i) (λ { (var j) → hit (j , refl) ; _ → miss }) refl
    term? (integer i) = split integer (integer? i) (λ { (integer j) → hit (j , refl) ; _ → miss }) refl
    term? (bit b) = split bit (bool? b) (λ { (bit v) → hit (v , refl) ; _ → miss }) refl
    term? sole = atom (λ { sole → hit refl ; _ → miss }) tt
    term? (nil a) = split nil (type? a) (λ { (nil t) → hit (t , refl) ; _ → miss }) refl
    term? (put c l r) = split (λ (k , x , y) → put k x y) (pair? c and′ term? l and′ term? r)
      (λ { (put k x y) → hit ((k , x , y) , refl) ; _ → miss }) refl
    term? (inject s a t) = split (λ (k , b , x) → inject k b x) (side? s and′ type? a and′ term? t)
      (λ { (inject k b x) → hit ((k , b , x) , refl) ; _ → miss }) refl
    term? (grow a i s t) = split (λ (b , j , k , x) → grow b j k x)
      (type? a and′ type? i and′ side? s and′ term? t)
      (λ { (grow b j k x) → hit ((b , j , k , x) , refl) ; _ → miss }) refl
    term? (lam a t) = split (λ (b , u) → lam b u) (type? a and′ term? t)
      (λ { (lam b u) → hit ((b , u) , refl) ; _ → miss }) refl
    term? (app s t) = split (λ (u , v) → app u v) (term? s and′ term? t)
      (λ { (app u v) → hit ((u , v) , refl) ; _ → miss }) refl
    term? (let-in s t) = split (λ (u , v) → let-in u v) (term? s and′ term? t)
      (λ { (let-in u v) → hit ((u , v) , refl) ; _ → miss }) refl
    term? (entry f) = split entry (name? f) (λ { (entry g) → hit (g , refl) ; _ → miss }) refl
    term? (invoke f xs) = split (λ (g , ys) → invoke g ys) (name? f and′ terms? xs)
      (λ { (invoke g ys) → hit ((g , ys) , refl) ; _ → miss }) refl
    term? (match t r) = split (λ (u , s) → match u s) (term? t and′ rows? r)
      (λ { (match u s) → hit ((u , s) , refl) ; _ → miss }) refl

    terms? : Eq (List Term)
    terms? [] = nil?
    terms? (x ∷ xs) = cons? (term? x) (terms? xs)

    rows? : Eq Rows
    rows? end = atom (λ { end → hit refl ; _ → miss }) tt
    rows? (arm p g t r) = split (λ (q , h , u , s) → arm q h u s)
      (pattern? p and′ tests? g and′ term? t and′ rows? r)
      (λ { (arm q h u s) → hit ((q , h , u , s) , refl) ; _ → miss }) refl

    tests? : Eq Tests
    tests? done = atom (λ { done → hit refl ; _ → miss }) tt
    tests? (check p t g) = split (λ (q , u , h) → check q u h) (pattern? p and′ term? t and′ tests? g)
      (λ { (check q u h) → hit ((q , u , h) , refl) ; _ → miss }) refl

  mutual
    val? : Eq Value
    val? (neutral i) = split neutral (nat? i) (λ { (neutral j) → hit (j , refl) ; _ → miss }) refl
    val? (other ks i) = split (λ (js , j) → other js j) (list? integer? ks and′ nat? i)
      (λ { (other js j) → hit ((js , j) , refl) ; _ → miss }) refl
    val? (lit i) = split lit (integer? i) (λ { (lit j) → hit (j , refl) ; _ → miss }) refl
    val? (flag b) = split flag (bool? b) (λ { (flag v) → hit (v , refl) ; _ → miss }) refl
    val? one = atom (λ { one → hit refl ; _ → miss }) tt
    val? none = atom (λ { none → hit refl ; _ → miss }) tt
    val? (pack c l r) = split (λ (k , x , y) → pack k x y) (pair? c and′ val? l and′ val? r)
      (λ { (pack k x y) → hit ((k , x , y) , refl) ; _ → miss }) refl
    val? (wrap s v) = split (λ (k , x) → wrap k x) (side? s and′ val? v)
      (λ { (wrap k x) → hit ((k , x) , refl) ; _ → miss }) refl
    val? (closure t ρ) = split (λ (u , ξ) → closure u ξ) (term? t and′ env? ρ)
      (λ { (closure u ξ) → hit ((u , ξ) , refl) ; _ → miss }) refl
    val? (global f) = split global (name? f) (λ { (global g) → hit (g , refl) ; _ → miss }) refl

    env? : Eq Env
    env? [] = nil?
    env? (x ∷ xs) = cons? (val? x) (env? xs)

  retry? : Eq Retry
  retry? (retry x ρ i r) = split (λ (y , ξ , j , s) → retry y ξ j s)
    (val? x and′ env? ρ and′ nat? i and′ rows? r)
    (λ { (retry y ξ j s) → hit ((y , ξ , j , s) , refl) }) refl

  job? : Eq Job
  job? (run t ρ) = split (λ (u , ξ) → run u ξ) (term? t and′ env? ρ)
    (λ { (run u ξ) → hit ((u , ξ) , refl) ; _ → miss }) refl
  job? (return v) = split return (val? v) (λ { (return w) → hit (w , refl) ; _ → miss }) refl
  job? (call-zero f) = split call-zero (name? f) (λ { (call-zero g) → hit (g , refl) ; _ → miss }) refl
  job? (apply f x) = split (λ (g , y) → apply g y) (val? f and′ val? x)
    (λ { (apply g y) → hit ((g , y) , refl) ; _ → miss }) refl
  job? (select r) = split select (retry? r) (λ { (select s) → hit (s , refl) ; _ → miss }) refl
  job? (guards r g t ρ) = split (λ (s , h , u , ξ) → guards s h u ξ)
    (retry? r and′ tests? g and′ term? t and′ env? ρ)
    (λ { (guards s h u ξ) → hit ((s , h , u , ξ) , refl) ; _ → miss }) refl

  frame? : Eq Frame
  frame? (fun t ρ) = split (λ (u , ξ) → fun u ξ) (term? t and′ env? ρ)
    (λ { (fun u ξ) → hit ((u , ξ) , refl) ; _ → miss }) refl
  frame? (arg x) = split arg (val? x) (λ { (arg y) → hit (y , refl) ; _ → miss }) refl
  frame? (first c t ρ) = split (λ (k , u , ξ) → first k u ξ) (pair? c and′ term? t and′ env? ρ)
    (λ { (first k u ξ) → hit ((k , u , ξ) , refl) ; _ → miss }) refl
  frame? (second c x) = split (λ (k , y) → second k y) (pair? c and′ val? x)
    (λ { (second k y) → hit ((k , y) , refl) ; _ → miss }) refl
  frame? (side s) = split side (side? s) (λ { (side k) → hit (k , refl) ; _ → miss }) refl
  frame? (let-body t ρ) = split (λ (u , ξ) → let-body u ξ) (term? t and′ env? ρ)
    (λ { (let-body u ξ) → hit ((u , ξ) , refl) ; _ → miss }) refl
  frame? (cases r ρ) = split (λ (s , ξ) → cases s ξ) (rows? r and′ env? ρ)
    (λ { (cases s ξ) → hit ((s , ξ) , refl) ; _ → miss }) refl
  frame? (guard r p g t ρ) = split (λ (s , q , h , u , ξ) → guard s q h u ξ)
    (retry? r and′ pattern? p and′ tests? g and′ term? t and′ env? ρ)
    (λ { (guard s q h u ξ) → hit ((s , q , h , u , ξ) , refl) ; _ → miss }) refl

-- The congruence rule aligns a complete pattern (including written
-- field order) and the value whose test is pending.
pattern-eq : Eq Pattern
pattern-eq = pattern?

terms-eq : Eq (List Term)
terms-eq = terms?

value-eq : Eq Value
value-eq = val?

state? : Eq State
state? (j ▷ k) = split (λ (t , l) → t ▷ l) (job? j and′ list? frame? k)
  (λ { (t ▷ l) → hit ((t , l) , refl) }) refl
