{-# OPTIONS --safe --without-K #-}

module Effects.Scoped where

open import Foundation
open import Effects.Tree

private
  variable
    i j : Level
    A : Set i
    B : Set j
    X R : Set
    S T M N : Signature

-- O and M distinguish ordinary occurrences from occurrences with an
-- answer obligation. Their command labels may coincide. M operations
-- cannot abandon a suspended segment. Ordinary ones expose two exits:
-- the remainder under each possible reply, and the work due on discard.
data Block (O M : Signature) (A : Set i) : Set i where
  yield : A → Block O M A
  suspend : (q : Command O) → (Reply O q → Block O M A) → Tree M ⊤ → Block O M A
  require : (q : Command M) → (Reply M q → Block O M A) → Block O M A

infixl 1 _then_
_then_ : Block S M A → (A → Block S M B) → Block S M B
yield a then f = f a
suspend q k d then f = suspend q (λ r → k r then f) d
require q k then f = require q (λ r → k r then f)

infixr 5 _∙_
_∙_ : Tree M ⊤ → Tree M ⊤ → Tree M ⊤
x ∙ y = x >>= λ _ → y

ordinary : Tree S A → Block S M A
ordinary (done a) = yield a
ordinary (ask q k) = suspend q (λ r → ordinary (k r)) (done tt)

mandatory : Tree M A → Block S M A
mandatory (done a) = yield a
mandatory (ask q k) = require q (λ r → mandatory (k r))

-- An action is appended only on the two paths that leave its block.
-- A request does not run that action. At most one exit can be chosen.
defer : Tree M ⊤ → Block S M A → Block S M A
defer action (yield a) = mandatory action then λ _ → yield a
defer action (suspend q k d) = suspend q (λ r → defer action (k r)) (d ∙ action)
defer action (require q k) = require q (λ r → defer action (k r))

-- Run a prefix while retaining a suspended segment. Its ordinary
-- abort happens above the owner. Success transfers control and does
-- not implicitly run the held cleanup a second time.
holding : Tree M ⊤ → Block S M A → (A → Block S M B) → Block S M B
holding due (yield a) f = f a
holding due (suspend q k d) f = suspend q (λ r → holding due (k r) f) (d ∙ due)
holding due (require q k) f = require q (λ r → holding due (k r) f)

-- The resumption is unavailable to the prefix, to finalizers and to the
-- suffix. A script can register arm-local jobs spanning the call.
data Script (O M : Signature) (R : Set) (B : Set j) : Set (lsuc lzero ⊔ j) where
  leave : B → Script O M R B
  resume : R → (B → Block O M B) → Script O M R B
  prefix : {X : Set} → Block O M X → (X → Script O M R B) → Script O M R B
  register : Tree M ⊤ → Script O M R B → Script O M R B

data Arm (O M : Signature) (R : Set) (B : Set j) : Set (lsuc lzero ⊔ j) where
  explicit : Block O M B → Arm O M R B
  named : Script O M R B → Arm O M R B

execute : (R → Block T M B) → Tree M ⊤ → Tree M ⊤ → Script T M R B → Block T M B
execute k saved arm (leave b) = mandatory (arm ∙ saved) then λ _ → yield b
execute k saved arm (resume r after) = defer arm (k r then after)
execute k saved arm (prefix x f) = holding (arm ∙ saved) x (λ a → execute k saved arm (f a))
execute k saved arm (register job rest) = execute k saved (job ∙ arm) rest

enter : (R → Block T M B) → Tree M ⊤ → Arm T M R B → Block T M B
enter k saved (explicit body) = mandatory saved then λ _ → body
enter k saved (named script) = execute k saved (done tt) script

-- Responders inside a possibly discarded segment can run a finite
-- prefix and must deliver the dependent reply. They do not receive
-- the absent normal result. The same code serves both exit paths.
Service : Signature → Signature → Set
Service M N = (q : Command M) → Tree N (Reply M q)

release : Service M N → Tree (M ⊕ N) A → Tree N A
release serve (done x) = done x
release serve (ask (inl q) k) = serve q >>= λ r → release serve (k r)
release serve (ask (inr q) k) = ask q (λ r → release serve (k r))

Arms : Signature → Signature → Signature → Set j → Set (lsuc lzero ⊔ j)
Arms S T N B = (q : Command S) → Arm T N (Reply S q) B

handle : (A → Block T N B) → Arms S T N B → Service M N →
         Block (S ⊕ T) (M ⊕ N) A → Block T N B
handle ret arms serve (yield a) = ret a
handle ret arms serve (suspend (inl q) k d) =
  enter (λ r → handle ret arms serve (k r)) (release serve d) (arms q)
handle ret arms serve (suspend (inr q) k d) =
  suspend q (λ r → handle ret arms serve (k r)) (release serve d)
handle ret arms serve (require (inl q) k) =
  mandatory (serve q) then (λ r → handle ret arms serve (k r))
handle ret arms serve (require (inr q) k) =
  require q (λ r → handle ret arms serve (k r))

-- A responder outside the discarded segment, in contrast, may compute
-- with the answer to the resumed continuation.
Survivor : Signature → Signature → Set j → Set j
Survivor M T B = (q : Command M) → Tree T (Reply M q × (B → Tree T B))

finish : (A → Tree T B) → Survivor M T B → Block ∅ M A → Tree T B
finish ret arms (yield a) = ret a
finish ret arms (suspend () _ _)
finish ret arms (require q k) = arms q >>= λ h → finish ret arms (k (fst h)) >>= snd h

run-block : Block ∅ ∅ A → A
run-block (yield a) = a
run-block (suspend () _ _)
run-block (require () _)

-- Both exits are structurally well founded. The discard branch needs
-- a complete response chain even when there is no possible normal reply.
data Finishes {i} {S M : Signature} {A : Set i} : Block S M A → Set i where
  end : ∀ a → Finishes (yield a)
  both : ∀ q {k d} → ((r : Reply S q) → Finishes (k r)) → Finite d → Finishes (suspend q k d)
  must : ∀ q {k} → ((r : Reply M q) → Finishes (k r)) → Finishes (require q k)

finite-block : (t : Block S M A) → Finishes t
finite-block (yield a) = end a
finite-block (suspend q k d) = both q (λ r → finite-block (k r)) (finite d)
finite-block (require q k) = must q (λ r → finite-block (k r))
