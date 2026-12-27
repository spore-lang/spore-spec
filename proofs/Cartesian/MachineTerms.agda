{-# OPTIONS --safe --without-K #-}

-- Compile a machine varying in a dependent environment to an
-- actual runtime body. The choice of action is shared. The
-- returned value and the next state carry data at every reading.
module Cartesian.MachineTerms where

open import Foundation
open import Cartesian.Pointed using (Type; Family; El; specialize; forget; sum; pull)
open import Cartesian.ProbeTypes using (Hom)
import Cartesian.Higher
open import Cartesian.OpenProducts using (Term; evaluate; module Scope; module Reindex)
open import Cartesian.ProtectedTerms using (module Effect)
open import Cartesian.Container using (IsSet)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Leaves using (module Control)
open import Cartesian.Unfold using (module Semantics)
open import Cartesian.Guarded using (module Model)
import Purity.Partial as P
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

private
  variable
    i k : Level
    S : Signature

record Lift {i} (j : Level) (A : Set i) : Set (i ⊔ j) where
  constructor lift
  field lower : A
open Lift

Mark : {A : Set i} {X : Set k} → (A → Set i) → (X → Set k) → P.Step S A X → Set (i ⊔ k)
Mark {k = k} H G (P.halt a) = Lift k (H a)
Mark {i = i} H G (P.tick x) = Lift i (G x)
Mark {i = i} H G (P.send c f) = Lift i (∀ r → G (f r))

module For (R : Rules) (S : Signature) (s : IsSet (Command S)) where
  open Derived R using (funext)
  open Model R S s using (done; delay; request)
  open Trees R S s using (Program; module T)
  open Control R S s using (TreeOf; Last; module Colour)
  open Semantics R S s using (module From; module Experiments)
  open Effect R S s using (Body; module AtEnv)

  -- Read just one probe. Keeping this recursion independent of
  -- all other probes gives substitution by computation.
  module Local {i k} {A : Set i} {X : Set k} (H : A → Set i) (G : X → Set k)
      (m : P.Machine S A X) (step : ∀ x → G x → Mark H G (m x)) where
    shared : X → TreeOf A
    shared x = Colour.read A (From.run m x)
    mark : ∀ n x → G x →
      (r : Last n (T.observe (fst (shared x)) (suc n))) →
      H (snd (shared x) (n , r))
    mark zero x u r with m x | step x u
    ... | P.halt a | v = lower v
    ... | P.tick y | v = abort (snd r)
    ... | P.send q k | v = abort (snd r)
    mark (suc n) x u r with m x | step x u
    ... | P.halt a | v = abort (snd r)
    ... | P.tick y | v = mark n y (lower v) (snd r)
    ... | P.send q k | v = mark n (k (fst r)) (lower v (fst r)) (snd r)

    module Pointed (a : ∀ b → H b) (u : ∀ x → G x) where
      default : ∀ (d : P.Step S A X) → Mark H G d
      default (P.halt b) = lift (a b)
      default (P.tick y) = lift (u y)
      default (P.send q f) = lift (λ r → u (f r))
      Preserves = ∀ x → step x (u x) ≡ default (m x)
      all : Preserves → ∀ n x r → mark n x (u x) r ≡ a (snd (shared x) (n , r))
      all p zero x r with m x | step x (u x) | p x
      ... | P.halt b | ._ | refl = refl
      ... | P.tick y | v | e = abort (snd r)
      ... | P.send q f | v | e = abort (snd r)
      all p (suc n) x r with m x | step x (u x) | p x
      ... | P.halt b | v | e = abort (snd r)
      ... | P.tick y | ._ | refl = all p n y (snd r)
      ... | P.send q f | ._ | refl = all p n (f (fst r)) (snd r)

  module On {J i k} (A : Type J i) (X : Type J k)
     (m : P.Machine S (fst A) (fst X))
     (step : ∀ x α → snd (forget X) α x → Mark (snd (forget A) α) (snd (forget X) α) (m x)) where

    module C = Colour (fst A) using (shape; read; values)
    shared : fst X → TreeOf (fst A)
    shared x = C.read (From.run m x)
    mark : ∀ n α x → snd (forget X) α x →
      (r : Last n (T.observe (fst (shared x)) (suc n))) →
      snd (forget A) α (snd (shared x) (n , r))
    mark n α = Local.mark (snd (forget A) α) (snd (forget X) α) m (λ x → step x α) n

    -- Run the machine on a complete value of the state type.
    extend : ∀ d → (∀ α → Mark (snd (forget A) α) (snd (forget X) α) d) → P.Step S (El A) (El X)
    extend (P.halt a) v = P.halt (a , λ α → lower (v α))
    extend (P.tick y) v = P.tick (y , λ α → lower (v α))
    extend (P.send q k) v = P.send q (λ r → k r , λ α → lower (v α) r)
    machine : P.Machine S (El A) (El X)
    machine (x , u) = extend (m x) (λ α → step x α (u α))

    compile : El X → TreeOf (El A)
    compile (x , u) = fst (shared x) , λ l → snd (shared x) l , λ α → mark (fst l) α x (u α) (snd l)

    module U = Colour (El A) using (read; write; Stage; at-depth; agree; back-to-program)
    private
      actual = From.run machine
      held : ∀ n x → T.observe (fst (compile x)) n ≡ T.observe (fst (U.read (actual x))) n
      held zero x = refl
      held (suc n) (x , u) with m x | step x
      ... | P.halt a | v = refl
      ... | P.tick y | v = cong (delay ,_) (funext λ _ → held n (y , λ α → lower (v α (u α))))
      ... | P.send q k | v = cong (request q ,_) (funext λ r → held n (k r , λ α → lower (v α (u α)) r))

      stage : ∀ n x → U.at-depth n (compile x) ≡ U.at-depth n (U.read (actual x))
      stage zero (x , u) with m x | step x
      ... | P.halt a | v = refl
      ... | P.tick y | v = cong ((delay , (λ _ → Cartesian.Guarded.cut)) ,_) (funext λ { (_ , ()) })
      ... | P.send q k | v = cong ((request q , (λ _ → Cartesian.Guarded.cut)) ,_) (funext λ { (_ , ()) })
      stage (suc n) (x , u) with m x | step x
      ... | P.halt a | v = cong ((done , (λ _ → tt)) ,_) (funext λ { (_ , ()) })
      ... | P.tick y | v = cong pause (stage n (y , λ α → lower (v α (u α))))
        where
          pause : U.Stage n → U.Stage (suc n)
          pause (z , h) = (delay , λ _ → z) , λ r → h (snd r)
      ... | P.send q k | v = cong issue (funext λ r → stage n (k r , λ α → lower (v α (u α)) r))
        where
          issue : (Task.Tree.Reply S q → U.Stage n) → U.Stage (suc n)
          issue f = (request q , λ r → fst (f r)) , λ r → snd (f (fst r)) (snd r)

    preserves : ∀ x → U.write (compile x) ≡ From.run machine x
    preserves x = trans (cong U.write (U.agree _ _ (T.Equality.ext ⊤ λ n → held n x) (λ n → stage n x)))
      (U.back-to-program _)

  record Driver {J h i k} (Γ : Type J h) (A : Family Γ i) (X : Family Γ k) : Set (h ⊔ i ⊔ k) where
    field
      command : ∀ z → P.Machine S (fst A z) (fst X z)
      update : ∀ α z u x → fst (snd X α z u x) → Mark (λ a → fst (snd A α z u a))
        (λ y → fst (snd X α z u y)) (command z x)
  open Driver

  module In {J h i k} (Γ : Type J h) (A : Family Γ i) (X : Family Γ k) where
    body : Driver Γ A X → Term Γ X → Body Γ A
    fst (body d state) z = Colour.read (fst A z) (From.run (command d z) (fst state z))
    snd (body d state) α z u (n , r) =
      Local.mark (λ a → fst (snd A α z u a)) (λ y → fst (snd X α z u y)) (command d z)
        (update d α z u) n (fst state z) (snd state α z u) r

    module Run (d : Driver Γ A X) (state : Term Γ X) (γ : El Γ) where
      module D = On (specialize Γ A γ) (specialize Γ X γ) (command d (fst γ))
        (λ x α → update d α (fst γ) (snd γ α) x) using (preserves; machine)
      module Z = AtEnv Γ A γ using (Result; run)
      start = evaluate Γ X state γ
      compiled = Z.run (body d state)
      executes : compiled ≡ From.run D.machine start
      executes = D.preserves start
      read = Semantics.AtType.out R S s Z.Result
      test : ∀ p → P.observe p D.machine start ≡ P.observe p read compiled
      test p = trans (Experiments.agrees D.machine p start) (cong (P.observe p read) (sym executes))

    module Change {I j} (δ : I → J) (Δ : Type I j) (σ : Hom (forget Δ) (forget (pull δ Γ))) where
      open Reindex δ Γ Δ σ using (family; term)
      new : Driver Γ A X → Driver Δ (family A) (family X)
      command (new d) z = command d (fst σ z)
      update (new d) β z u = update d (δ β) (fst σ z) (snd σ β z u)

  module Again {J I h i j k} (Γ : Type J h) (A : Family Γ i) (X : Family Γ k)
      (δ : I → J) (Δ : Type I j) (σ : Hom (forget Δ) (forget (pull δ Γ))) where
    open Reindex δ Γ Δ σ using (family; term)
    module Old = In Γ A X using (body; module Change)
    module New = In Δ (family A) (family X) using (body)
    substitute : ∀ d x → Effect.ChangeOf.change R S s δ Γ Δ σ A A (Old.body d x) ≡
      New.body (Old.Change.new δ Δ σ d) (term X x)
    substitute d x = refl

  -- Specialize to the argument telescope. This is the actual
  -- application operation used by the dependent arrow.
  module Arrow {J h i j k} (Γ : Type J h) (A : Family Γ i) (D : Family (sum Γ A) j)
       (X : Family (sum Γ A) k) (d : Driver (sum Γ A) D X) (state : Term (sum Γ A) X) where
    open Scope Γ A using (pair)
    module F = Scope.Runtime Γ A D R S s using (arrow; abstraction; module AtEnv)
    term : Term Γ F.arrow
    term = Cartesian.Higher.encode F.abstraction (In.body (sum Γ A) D X d state)
    module Call (γ : El Γ) (x : El (specialize Γ A γ)) where
      module U = In.Run (sum Γ A) D X d state (pair γ x) using (module D; start; read; test; executes)
      computes : F.AtEnv.call γ term x ≡ From.run U.D.machine U.start
      computes = U.executes
      observes : ∀ p → P.observe p U.read (F.AtEnv.call γ term x) ≡ P.observe p U.D.machine U.start
      observes p = sym (U.test p)
