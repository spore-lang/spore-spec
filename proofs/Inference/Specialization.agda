{-# OPTIONS --safe --without-K #-}

-- A successful call retains the types of the actuals in their original
-- positions. After a substitution two positions may contain the same
-- term. Never recover the earlier classifier by searching for that term.
open import Foundation
open import Cartesian.Decision using (Decide)

module Inference.Specialization {Name : Set} (names : Decide Name) where

open import Inference.Telescope names
open import Data.Decision using (All; prepend)

private
  _>>=_ = then-match

-- Check every reference before extending the prefix. In particular,
-- access to a later field is invalid even if the final prefix is long
-- enough. The very same traversal serves constructors and callbacks.
specialize : Prefix → List Binder → List Code → Choice (Prefix × List Code)
specialize ρ [] [] = hit (ρ , [])
specialize ρ (b ∷ bs) (x ∷ xs) = do
  t ← Extension.read ρ (domain b)
  τ , ts ← specialize (snoc ρ b x) bs xs
  hit (τ , t ∷ ts)
specialize _ _ _ = miss

arity : ∀ ρ ps xs {τ ts} → specialize ρ (map ordinary ps) xs ≡ hit (τ , ts) →
  length ts ≡ length ps
arity ρ [] [] refl = refl
arity ρ [] (_ ∷ _) ()
arity ρ (_ ∷ _) [] ()
arity ρ (p ∷ ps) (x ∷ xs) eq with Extension.read ρ p
  | specialize (snoc ρ (ordinary p) x) (map ordinary ps) xs in e | eq
... | miss | _ | ()
... | hit _ | miss | ()
... | hit _ | hit (τ , ts) | refl = cong suc (arity (snoc ρ (ordinary p) x) ps xs e)

-- A field was checked before its own value was available. Reading
-- its classifier in the completed telescope gives exactly the same
-- answer. This direction does not validate forward references.
private
  later : ∀ us xs ys p {t} → inst us xs p ≡ hit t → inst us (xs ++ ys) p ≡ hit t
  later us xs [] p e rewrite ++-unit xs = e
  later us xs (y ∷ ys) p {t} e = subst (λ zs → inst us zs p ≡ hit t)
    (++-assoc xs (y ∷ []) ys)
    (later us (xs ++ y ∷ []) ys p (Extension.grow (prefix us xs) (ordinary p) y p e))

field-type : ∀ us xs ps ys {τ ts} → specialize (prefix us xs) (map ordinary ps) ys ≡ hit (τ , ts) →
  ∀ i {p} → lookup i ps ≡ hit p → lookup i ts ≡ inst us (xs ++ ys) p
field-type us xs [] ys e i ()
field-type us xs (p ∷ ps) [] ()
field-type us xs (p ∷ ps) (y ∷ ys) e i {q} h with inst us xs p in t
  | specialize (prefix us (xs ++ y ∷ [])) (map ordinary ps) ys in d | e
... | miss | _ | ()
... | hit _ | miss | ()
... | hit v | hit (τ , ts) | refl with i | h
...   | zero | refl = sym (later us xs (y ∷ ys) p t)
...   | suc j | k = trans (field-type us (xs ++ y ∷ []) ps ys d j k)
    (cong (λ zs → inst us zs q) (++-assoc xs (y ∷ []) ys))

-- Each change of scope acts on every occurrence of a position. The
-- action on a pattern follows from its action on the lookups alone.
private
  replace : (ℕ → Pattern) → Pattern → Pattern
  replace f (prior i) = f i
  replace f (meta i) = meta i
  replace f (rigid t) = rigid t
  replace f (p ∗ q) = replace f p ∗ replace f q

  replaced : ∀ us xs ys f → (∀ i → inst us xs (f i) ≡ lookup i ys) →
    ∀ p → inst us xs (replace f p) ≡ inst us ys p
  replaced us xs ys f e (prior i) = e i
  replaced us xs ys f e (meta i) = refl
  replaced us xs ys f e (rigid t) = refl
  replaced us xs ys f e (p ∗ q) = cong₂ _⊛_ (replaced us xs ys f e p) (replaced us xs ys f e q)

  top : Pattern → ℕ → Pattern
  top a zero = a
  top a (suc i) = prior i

  -- Slot zero is the subject. The first field has opened into n
  -- positions. The remaining fields follow the entire prefix.
  inside : ℕ → Pattern → ℕ → Pattern
  inside n a zero = prior 0
  inside n a (suc zero) = replace (prior ∘ suc) a
  inside n a (suc (suc i)) = prior (suc (n + i))

  transpose : ℕ → Pattern
  transpose zero = prior 1
  transpose (suc zero) = prior 0
  transpose i@(suc (suc _)) = prior i

  skip : ∀ (xs ys : List Code) i → lookup (length xs + i) (xs ++ ys) ≡ lookup i ys
  skip [] ys i = refl
  skip (_ ∷ xs) ys i = skip xs ys i

-- Insert the subject before the fields of a projection.
project : Pattern → Pattern
project = replace (prior ∘ suc)

projected : ∀ us xs x p → inst us (x ∷ xs) (project p) ≡ inst us xs p
projected us xs x = replaced us (x ∷ xs) xs (prior ∘ suc) (λ _ → refl)

-- Substitute the actual constructor for the original subject in a
-- callback type. The other slots revert to the field numbering.
rebuild : Pattern → Pattern → Pattern
rebuild a = replace (top a)

rebuilt : ∀ us xs a p {x} → inst us xs a ≡ hit x →
  inst us xs (rebuild a p) ≡ inst us (x ∷ xs) p
rebuilt us xs a p {x} e = replaced us xs (x ∷ xs) (top a) (λ { zero → e ; (suc _) → refl }) p

-- Exchange every occurrence in the result together with the two
-- operands. Even out-of-scope references still give the same failure.
exchange : Pattern → Pattern
exchange = replace transpose

exchanged : ∀ us x y p → inst us (y ∷ x ∷ []) (exchange p) ≡ inst us (x ∷ y ∷ []) p
exchanged us x y = replaced us (y ∷ x ∷ []) (x ∷ y ∷ []) transpose
  (λ { zero → refl ; (suc zero) → refl ; (suc (suc _)) → refl })

-- A projection of the first field still means the *whole* tag, even
-- if its payload has zero or several components. Nothing about the
-- types or distinctness of the values in the suffix is needed here.
nested : ℕ → Pattern → Pattern → Pattern
nested n a = replace (inside n a)

nested-at : ∀ us xs ys z a p {x} → inst us xs a ≡ hit x →
  inst us (z ∷ (xs ++ ys)) (nested (length xs) a p) ≡ inst us (z ∷ x ∷ ys) p
nested-at us xs ys z a p {x} e =
  replaced us (z ∷ (xs ++ ys)) (z ∷ x ∷ ys) (inside (length xs) a)
    (λ { zero → refl
       ; (suc zero) → trans (projected us (xs ++ ys) z a) (later us xs ys a e)
       ; (suc (suc i)) → skip xs ys i }) p

module From (infer : Code → Choice Code) where
  open Over infer

  -- Every classifier was obtained at the original operand. Expose the
  -- evidence in source order, even when the implicit prefix is omitted.
  recognized : ∀ {ρ τ} bs (d : Feed ρ bs τ) → All (Witness ∘ infer) (arguments-of bs d)
  recognized [] _ ()
  recognized (b ∷ bs) (v , (h , _) , ds) = prepend h (recognized bs ds)

  known : ∀ f a want → In.Apply.Derivation infer f a want → All (Witness ∘ infer) (actuals a)
  known f a want d = suffix (fst d)
    (subst (All (Witness ∘ infer)) (source-order (implicit f) (slots f) spine)
      (recognized (telescope f) spine))
    where
    spine = assemble f a want d
    suffix : ∀ xs → All (Witness ∘ infer) (xs ++ actuals a) → All (Witness ∘ infer) (actuals a)
    suffix [] h = h
    suffix (_ ∷ xs) h = suffix xs (λ i → h (there i))

  private
    got : ∀ v (h : Witness (infer v)) → infer v ≡ hit (extract (infer v) h)
    got v h with infer v
    ... | hit _ = refl
    ... | miss = abort h

  classified : ∀ {ρ τ} bs (d : Feed ρ bs τ) →
    specialize ρ bs (arguments-of bs d) ≡ hit (τ , domains bs d)
  classified [] refl = refl
  classified (b ∷ bs) (x , (h , e) , d)
    rewrite trans e (got x h) | classified bs d = refl

-- Name substitution is simultaneous and may replace names by whole
-- applications. Relative indices keep their meaning under binders.
module Under (σ : Name → Code) where
  act : Code → Code
  act (ref i) = σ i
  act (x ∙ y) = act x ∙ act y

  pat : Pattern → Pattern
  pat (rigid x) = rigid (act x)
  pat (prior i) = prior i
  pat (meta i) = meta i
  pat (p ∗ q) = pat p ∗ pat q

  slot : Binder → Binder
  slot (generic p) = generic (pat p)
  slot (ordinary p) = ordinary (pat p)

  ctx : Prefix → Prefix
  ctx (prefix us xs) = prefix (map act us) (map act xs)

  option : Choice Code → Choice Code
  option miss = miss
  option (hit x) = hit (act x)

  get : ∀ i xs → lookup i (map act xs) ≡ option (lookup i xs)
  get i [] = refl
  get zero (_ ∷ _) = refl
  get (suc i) (_ ∷ xs) = get i xs

  pair : ∀ x y → (option x ⊛ option y) ≡ option (x ⊛ y)
  pair (hit x) (hit y) = refl
  pair (hit x) miss = refl
  pair miss _ = refl

  instantiate : ∀ us xs p → inst (map act us) (map act xs) (pat p) ≡ option (inst us xs p)
  instantiate us xs (rigid _) = refl
  instantiate us xs (prior i) = get i xs
  instantiate us xs (meta i) = get i us
  instantiate us xs (p ∗ q) rewrite instantiate us xs p | instantiate us xs q =
    pair (inst us xs p) (inst us xs q)

  private
    append : ∀ xs x → map act (xs ++ (x ∷ [])) ≡ map act xs ++ (act x ∷ [])
    append [] x = refl
    append (y ∷ ys) x = cong (act y ∷_) (append ys x)

    extend : ∀ ρ b x → snoc (ctx ρ) (slot b) (act x) ≡ ctx (snoc ρ b x)
    extend (prefix us xs) (ordinary _) x = cong (prefix _) (sym (append xs x))
    extend (prefix us xs) (generic _) x = cong (λ vs → prefix vs _) (sym (append us x))

    read : ∀ ρ b → Extension.read (ctx ρ) (domain (slot b)) ≡ option (Extension.read ρ (domain b))
    read ρ (generic p) = instantiate _ _ p
    read ρ (ordinary p) = instantiate _ _ p

  image : Choice (Prefix × List Code) → Choice (Prefix × List Code)
  image miss = miss
  image (hit (ρ , ts)) = hit (ctx ρ , map act ts)

  -- Holds also when a forward reference or arity error is encountered.
  commute : ∀ ρ bs xs → specialize (ctx ρ) (map slot bs) (map act xs) ≡ image (specialize ρ bs xs)
  commute ρ [] [] = refl
  commute ρ [] (_ ∷ _) = refl
  commute ρ (_ ∷ _) [] = refl
  commute ρ (b ∷ bs) (x ∷ xs) rewrite read ρ b | extend ρ b x | commute (snoc ρ b x) bs xs
    with Extension.read ρ (domain b) | specialize (snoc ρ b x) bs xs
  ... | miss | _ = refl
  ... | hit _ | miss = refl
  ... | hit _ | hit _ = refl

  module Call (infer : Code → Choice Code) (f : Declaration) (a : Arguments) (t : Code)
      (d : In.Apply.Derivation infer f a (hit t)) where
    open Over infer

    spine = assemble f a (hit t) d
    typed : specialize (prefix [] []) (map slot (telescope f)) (map act (arguments-of _ spine)) ≡
      hit (prefix (map act (fst d)) (map act (actuals a)) , map act (domains _ spine))
    typed = trans (commute (prefix [] []) (telescope f) (arguments-of _ spine))
      (cong image (From.classified infer (telescope f) spine))

    converted : inst (map act (fst d)) (map act (actuals a)) (pat (result f)) ≡ hit (act t)
    converted = trans (instantiate (fst d) (actuals a) (result f))
      (cong option (In.checked-result infer f a t (snd d)))
