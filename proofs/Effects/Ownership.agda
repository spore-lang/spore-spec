{-# OPTIONS --safe --without-K #-}

open import Foundation

-- A registration includes its action and its lexical and dispatch
-- environments. The proof is parametric in that whole immutable payload.
module Effects.Ownership {i : Level} (Job : Set i) where

open import Arithmetic.Natural hiding (unique)

infixr 5 _▷_
infixr 4 _∙_

data Stack : Set i where
  end : Stack
  _▷_ : Job → Stack → Stack
  boundary : Stack → Stack
  held : (suspended outer : Stack) → Stack

-- Append along the live spine only. A suspended segment is opaque.
_∙_ : Stack → Stack → Stack
end ∙ t = t
(x ▷ s) ∙ t = x ▷ (s ∙ t)
boundary s ∙ t = boundary (s ∙ t)
held p s ∙ t = held p (s ∙ t)

order : Stack → List Job
order end = []
order (x ▷ s) = x ∷ order s
order (boundary s) = order s
order (held p s) = order p ++ order s

order-append : (s t : Stack) → order (s ∙ t) ≡ order s ++ order t
order-append end t = refl
order-append (x ▷ s) t = cong (x ∷_) (order-append s t)
order-append (boundary s) t = order-append s t
order-append (held p s) t =
  trans (cong (order p ++_) (order-append s t)) (sym (++-assoc (order p) (order s) (order t)))

-- The small-step unwinder uses only the top frame. A held continuation
-- unfolds in place, before any actions below its owning arm.
data Drain : Stack → List Job → Set i where
  empty : Drain end []
  fire : ∀ {s xs} (x : Job) → Drain s xs → Drain (x ▷ s) (x ∷ xs)
  leave : ∀ {s xs} → Drain s xs → Drain (boundary s) xs
  release : ∀ {p s xs ys} → Drain p xs → Drain s ys → Drain (held p s) (xs ++ ys)

drain : (s : Stack) → Drain s (order s)
drain end = empty
drain (x ▷ s) = fire x (drain s)
drain (boundary s) = leave (drain s)
drain (held p s) = release (drain p) (drain s)

exact : ∀ {s xs} → Drain s xs → xs ≡ order s
exact empty = refl
exact (fire x d) = cong (x ∷_) (exact d)
exact (leave d) = exact d
exact (release p d) = cong₂ _++_ (exact p) (exact d)

unique : ∀ {s xs ys} → Drain s xs → Drain s ys → xs ≡ ys
unique p q = trans (exact p) (sym (exact q))

-- A move cannot install or run a job. A reply removes the held frame.
-- On a second suspension the resumed body therefore occurs only once.
data Move : Stack → Stack → Set i where
  suspend : ∀ {p s} → Move (p ∙ s) (held p s)
  resume : ∀ {arm p s} → Move (arm ∙ held p s) (p ∙ arm ∙ s)
  discard : ∀ {p s} → Move (held p s) (p ∙ s)
  enter : ∀ {s} → Move s (boundary s)
  exit : ∀ {s} → Move (boundary s) s

suspend-preserves : (p s : Stack) → order (p ∙ s) ≡ order (held p s)
suspend-preserves = order-append

unused-order : (arm p s : Stack) →
               order (arm ∙ held p s) ≡ order arm ++ order p ++ order s
unused-order arm p s = order-append arm (held p s)

resumed-order : (arm p s : Stack) →
                order (p ∙ arm ∙ s) ≡ order p ++ order arm ++ order s
resumed-order arm p s = trans (order-append p (arm ∙ s)) (cong (order p ++_) (order-append arm s))

explicit-order : (arm p s : Stack) →
                 order (held p (arm ∙ s)) ≡ order p ++ order arm ++ order s
explicit-order arm p s = cong (order p ++_) (order-append arm s)

-- The two event lists record registrations reached and jobs actually
-- started. Nested registration during cleanup is just another push.
data Execution : Stack → List Job → List Job → Stack → Set i where
  halt : ∀ {s} → Execution s [] [] s
  move : ∀ {s t u rs ds} → Move s t → Execution t rs ds u → Execution s rs ds u
  register : ∀ {s u rs ds} (x : Job) → Execution (x ▷ s) rs ds u → Execution s (x ∷ rs) ds u
  start : ∀ {s u rs ds} (x : Job) → Execution s rs ds u → Execution (x ▷ s) rs (x ∷ ds) u

module Count (weight : Job → ℕ) where
  count : List Job → ℕ
  count [] = zero
  count (x ∷ xs) = weight x + count xs

  add : (xs ys : List Job) → count (xs ++ ys) ≡ count xs + count ys
  add [] ys = refl
  add (x ∷ xs) ys = trans (cong (weight x +_) (add xs ys))
                         (sym (+-assoc (weight x) (count xs) (count ys)))

  balance : Stack → ℕ
  balance s = count (order s)

  join : (a b c : List Job) → count (a ++ b ++ c) ≡ count a + (count b + count c)
  join a b c = trans (add a (b ++ c)) (cong (count a +_) (add b c))

  transfer : ∀ {s t} → Move s t → balance s ≡ balance t
  transfer (suspend {p} {s}) = cong count (order-append p s)
  transfer (discard {p} {s}) = sym (cong count (order-append p s))
  transfer enter = refl
  transfer exit = refl
  transfer (resume {a} {p} {s}) =
    trans (cong count (unused-order a p s))
    (trans (join (order a) (order p) (order s))
    (trans (+-swap (balance a) (balance p) (balance s))
    (trans (sym (join (order p) (order a) (order s)))
           (sym (cong count (resumed-order a p s))))))

  conservation : ∀ {s rs ds t} → Execution s rs ds t →
                 balance s + count rs ≡ balance t + count ds
  conservation halt = refl
  conservation (move {rs = rs} step run) =
    trans (cong (_+ count rs) (transfer step)) (conservation run)
  conservation (register {s} {rs = rs} x run) =
    trans (+-swap (balance s) (weight x) (count rs))
    (trans (sym (+-assoc (weight x) (balance s) (count rs))) (conservation run))
  conservation (start {s} {u} {rs} {ds} x run) =
    trans (+-assoc (weight x) (balance s) (count rs))
    (trans (cong (weight x +_) (conservation run))
           (+-swap (weight x) (balance u) (count ds)))

  -- Choose weight to select one registration identity, one environment,
  -- or any collection of jobs. No tickets can disappear or be duplicated.
  completed : ∀ {rs ds} → Execution end rs ds end → count rs ≡ count ds
  completed = conservation

  exactly-once : ∀ {rs ds} → Execution end rs ds end → count rs ≡ 1 → count ds ≡ 1
  exactly-once run once = trans (sym (completed run)) once

sequence : ∀ {s t u rs ds rs′ ds′} → Execution s rs ds t → Execution t rs′ ds′ u →
           Execution s (rs ++ rs′) (ds ++ ds′) u
sequence halt q = q
sequence (move step p) q = move step (sequence p q)
sequence (register x p) q = register x (sequence p q)
sequence (start x p) q = start x (sequence p q)

-- Every stack has a finite unwinding execution. It consumes exactly its
-- own prefix and leaves the outer context intact.
unwind : (p s : Stack) → Execution (p ∙ s) [] (order p) s
unwind end s = halt
unwind (x ▷ p) s = start x (unwind p s)
unwind (boundary p) s = move exit (unwind p s)
unwind (held saved arm) s =
  move discard (sequence (unwind saved (arm ∙ s)) (unwind arm s))

end-right : (p : Stack) → (p ∙ end) ≡ p
end-right end = refl
end-right (x ▷ p) = cong (x ▷_) (end-right p)
end-right (boundary p) = cong boundary (end-right p)
end-right (held saved p) = cong (held saved) (end-right p)

drain-executes : ∀ {s xs} → Drain s xs → Execution s [] xs end
drain-executes {s} d =
  subst (λ jobs → Execution s [] jobs end) (sym (exact d))
        (subst (λ stack → Execution stack [] (order s) end) (end-right s) (unwind s end))
