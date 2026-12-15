{-# OPTIONS --safe --without-K #-}

module Erasure.Calling where

open import Foundation
open import Effects.Tree
open import Effects.Handler using (Arms; handle)
open import Erasure.Layout using
  (Layout; empty; retain; erase; Full; Kept; compact; Expr; Result; Valid; ok
  ; meaning; compile; simulate; handler-valid; lift-arms; continue; lift)

private
  variable
    i j k : Level
    Γ : Layout i j
    A : Set k
    S T : Signature

-- A direct call physically omits the erased argument. A uniform call
-- preserves the slot number with a dummy. No inhabitant of its original
-- type is required in either representation.
data Convention : Set where direct uniform : Convention

Packet : Convention → Layout i j → Set j
Packet m empty = ⊤
Packet m (retain Γ A) = Packet m Γ × A
Packet direct (erase Γ A) = Packet direct Γ
Packet uniform (erase Γ A) = Packet uniform Γ × ⊤

drop-slot : (m : Convention) → Packet m Γ → Packet m (erase Γ A)
drop-slot direct p = p
drop-slot uniform p = p , tt

decode : (m : Convention) → (Γ : Layout i j) → Packet m Γ → Kept Γ
decode m empty p = tt
decode m (retain Γ A) (p , x) = decode m Γ p , x
decode direct (erase Γ A) p = decode direct Γ p
decode uniform (erase Γ A) (p , _) = decode uniform Γ p

drop-correct : (m : Convention) (p : Packet m Γ) →
               decode m (erase Γ A) (drop-slot m p) ≡ decode m Γ p
drop-correct direct p = refl
drop-correct uniform p = refl

-- Later fields and default arguments can depend on previous retained
-- values. An erased pure default can inspect even the logical prefix.
-- A strict erased argument still evaluates after all its predecessors.
data Inputs (S : Signature) : ∀ {i j} → Layout i j → Setω where
  start : Inputs S empty
  supply : Inputs S Γ → (Kept Γ → Tree S A) → Inputs S (retain Γ A)
  execute : Inputs S Γ → (Kept Γ → Tree S A) → Inputs S (erase Γ A)
  skip : Inputs S Γ → (Full Γ → A) → Inputs S (erase Γ A)

source : Inputs S Γ → Tree S (Full Γ)
source start = done tt
source (supply {Γ = Γ} xs f) =
  source xs >>= λ ρ → f (compact Γ ρ) >>= λ a → done (ρ , a)
source (execute {Γ = Γ} xs f) =
  source xs >>= λ ρ → f (compact Γ ρ) >>= λ a → done (ρ , a)
source (skip xs proof) = source xs >>= λ ρ → done (ρ , proof ρ)

send : (m : Convention) → Inputs S Γ → Tree S (Packet m Γ)
send m start = done tt
send m (supply {Γ = Γ} xs f) =
  send m xs >>= λ p → f (decode m Γ p) >>= λ a → done (p , a)
send m (execute {Γ = Γ} xs f) =
  send m xs >>= λ p → f (decode m Γ p) >>= λ _ → done (drop-slot m p)
send m (skip xs proof) = send m xs >>= λ p → done (drop-slot m p)

Linked : (m : Convention) (Γ : Layout i j) → Full Γ → Packet m Γ → Set j
Linked m Γ ρ p = compact Γ ρ ≡ decode m Γ p

sent : (m : Convention) (xs : Inputs S Γ) → Rel (Linked m Γ) (source xs) (send m xs)
sent m start = result refl
sent m (supply {Γ = Γ} xs f) =
  bind-rel {f = λ ρ → f (compact Γ ρ) >>= λ a → done (ρ , a)}
           {g = λ p → f (decode m Γ p) >>= λ a → done (p , a)}
           (sent m xs) λ { {ρ} {p} h →
    bind-rel {f = λ a → done (ρ , a)} {g = λ a → done (p , a)}
             (subst (λ b → f (compact Γ ρ) ≈ f b) h (same (f (compact Γ ρ))))
             λ { {a} refl → result (cong (λ v → v , a) h) } }
sent m (execute {Γ = Γ} {A = A} xs f) =
  bind-rel {f = λ ρ → f (compact Γ ρ) >>= λ a → done (ρ , a)}
           {g = λ p → f (decode m Γ p) >>= λ _ → done (drop-slot m p)}
           (sent m xs) λ { {ρ} {p} h →
    bind-rel {f = λ a → done (ρ , a)} {g = λ _ → done (drop-slot m p)}
             (subst (λ b → f (compact Γ ρ) ≈ f b) h (same (f (compact Γ ρ))))
             λ _ → result (trans h (sym (drop-correct {A = A} m p))) }
sent m (skip {Γ = Γ} {A = A} xs proof) =
  bind-rel {f = λ ρ → done (ρ , proof ρ)} {g = λ p → done (drop-slot m p)}
           (sent m xs) λ { {b = p} h → result (trans h (sym (drop-correct {A = A} m p))) }

full-call : Inputs S Γ → Expr Γ S A → Tree S A
full-call xs body = source xs >>= meaning body

call : Convention → Inputs S Γ → Expr Γ S A → Tree S (Result A)
call {Γ = Γ} m xs body = send m xs >>= compile body ∘ decode m Γ

call-valid : (m : Convention) (xs : Inputs S Γ) (body : Expr Γ S A) →
             Rel Valid (full-call xs body) (call m xs body)
call-valid {Γ = Γ} m xs body =
  bind-rel {f = meaning body} {g = compile body ∘ decode m Γ} (sent m xs)
           λ { {a = ρ} h →
             subst (λ b → Rel Valid (meaning body ρ) (compile body b)) h (simulate body ρ) }

agree : {x : Tree S A} {y z : Tree S (Result A)} →
        Rel Valid x y → Rel Valid x z → y ≈ z
agree (result refl) (result refl) = result refl
agree (step q f) (step .q g) = step q λ a → agree (f a) (g a)

same-call : (xs : Inputs S Γ) (body : Expr Γ S A) →
            call direct xs body ≈ call uniform xs body
same-call xs body = agree (call-valid direct xs body) (call-valid uniform xs body)

-- An aborting arm need never evaluate later arguments or the callee.
-- An arm that answers a request reinstalls the rest of the packet build.
under-handler : ∀ {l} {B : Set l} (ret : A → Tree T B) (arms : Arms S T B)
                (m : Convention) (xs : Inputs (S ⊕ T) Γ) (body : Expr Γ (S ⊕ T) A) →
                Rel Valid (handle ret arms (full-call xs body))
                  (handle (continue (lift ∘ ret)) (lift-arms arms) (call m xs body))
under-handler ret arms m xs body = handler-valid ret arms (call-valid m xs body)


module NoRemainingParameters where
  import Erasure.Layout as L

  tick : Signature
  tick = signature ⊤ (λ _ → ℕ)

  layout : Layout lzero lzero
  layout = erase (erase empty ℕ) ℕ

  inputs : Inputs tick layout
  inputs = skip (execute start (λ _ → request tick tt)) (λ x → suc (snd x))

  empty-packet : Packet direct layout ≡ ⊤
  empty-packet = refl

  -- The first input still requests a response. The second may use its
  -- logical value, yet neither the value nor its successor is transmitted.
  still-strict : (m : Convention) →
    call m inputs (L.constant 17) ≈ ask tt (λ _ → done (ok 17))
  still-strict direct = same _
  still-strict uniform = same _
