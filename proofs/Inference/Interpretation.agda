{-# OPTIONS --safe --without-K #-}

module Inference.Interpretation where

open import Foundation
open import PathRules using (Rules)
open import Effects.Tree using (Signature; Tree; done; ask; _>>=_; _≈_; same; step)

-- Formation is checked at declaration time. In particular a variable
-- of arbitrary type cannot be used as a type by inspecting a later
-- instance of its carrier. The codomain of an operation can depend on
-- both the receiver and its argument.
data Position : Set where
  annotation callee : Position

record Operation {i} (V : Set i) : Set (i ⊔ lsuc lzero) where
  field
    Input : V → Set
    Output : (v : V) → Input v → Set
    execute : (v : V) (a : Input v) → Output v a
open Operation public

Rule : ∀ {i} → Set i → Position → Set (i ⊔ lsuc lzero)
Rule V annotation = V → Set
Rule V callee = Operation V

data Header : Set where
  written inferred : Header

record Declaration {i} (V : Set i) (p : Position) : Set (i ⊔ lsuc lzero) where
  constructor rule
  field
    header : Header
    body : Rule V p
open Declaration public

pull : ∀ {i j} {V : Set i} {W : Set j} (f : W → V) (p : Position) → Rule V p → Rule W p
pull f annotation A = A ∘ f
Input (pull f callee op) = Input op ∘ f
Output (pull f callee op) = λ v → Output op (f v)
execute (pull f callee op) = λ v → execute op (f v)

substitute : ∀ {i j} {V : Set i} {W : Set j} {p} → (W → V) → Declaration V p → Declaration W p
substitute {p = p} f d = rule (header d) (pull f p (body d))

substitution : ∀ {i j k} {V : Set i} {W : Set j} {X : Set k} {p} (f : W → V) (g : X → W) (d : Declaration V p) →
               substitute g (substitute f d) ≡ substitute (f ∘ g) d
substitution {p = annotation} f g (rule _ _) = refl
substitution {p = callee} f g (rule _ _) = refl

data Form : Set where
  already needs : Form

-- A direct rule is selected exclusively from this view. The conflict
-- flag refers to a checked coercion with the very same source and target.
-- A rule has no reference to another lookup table for its result.
data Result {i} (V : Set i) (p : Position) : Set (i ⊔ lsuc lzero) where
  retain reject : Result V p
  expand : Rule V p → Result V p

select : ∀ {i} {V : Set i} {p} → Form → Bool → List (Declaration V p) → Result V p
select _ _ (_ ∷ _ ∷ _) = reject
select already _ _ = retain
select needs true _ = reject
select needs false [] = reject
select needs false (d ∷ []) = expand (body d)

unique : ∀ {i} {V : Set i} {p} {f b} {ds : List (Declaration V p)} {r s : Rule V p} →
         select f b ds ≡ expand r → select f b ds ≡ expand s → r ≡ s
unique {V = V} {p} {r = r} u v = cong recover (trans (sym u) v)
  where
  recover : Result V p → Rule V p
  recover (expand x) = x
  recover retain = r
  recover reject = r

same-rule : ∀ {i} {V : Set i} {p} (r : Rule V p) →
             select {V = V} {p = p} needs false (rule written r ∷ []) ≡
             select needs false (rule inferred r ∷ [])
same-rule r = refl

module Application {i} {V : Set i} (d : Declaration V callee) where
  op = body d

  apply : (v : V) (a : Input op v) → Output op v a
  apply = execute op

  expanded : ∀ {j} {W : Set j} (f : W → V) (w : W) (a : Input op (f w)) →
             execute (body (substitute f d)) w a ≡ apply (f w) a
  expanded f w a = refl

  -- Package the dependent input with the receiver so that equality of
  -- the pair carries all the required transports.
  Source = Σ V (Input op)
  Target : Source → Set
  Target (v , a) = Output op v a

  call : (s : Source) → Target s
  call (v , a) = apply v a

  congruent : ∀ {x y} (p : x ≡ y) → subst Target p (call x) ≡ call y
  congruent refl = refl

  module Along (rules : Rules) where
    open Rules rules
    compatible : ∀ {x y} (p : Path x y) → Path (transport Target p (call x)) (call y)
    compatible {x} p = induction (λ y q → Path (transport Target q (call x)) (call y))
      (transport-refl Target (call x)) p

  module Evaluation (S : Signature) (argument : (v : V) → Tree S (Input op v)) where
    acquire : Tree S V → Tree S (Σ V λ v → (a : Input op v) → Output op v a)
    acquire receiver = receiver >>= λ v → done (v , apply v)

    invoke : Tree S V → Tree S (Σ Source Target)
    invoke receiver = acquire receiver >>= λ where
      (v , f) → argument v >>= λ a → done ((v , a) , f a)

    once : (t : Tree S V) →
      invoke t ≈ (t >>= λ v → argument v >>= λ a → done ((v , a) , call (v , a)))
    once (done v) = same (invoke (done v))
    once (ask c k) = step c λ r → once (k r)
