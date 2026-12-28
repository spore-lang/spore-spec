{-# OPTIONS --safe --without-K #-}

-- Generic tests for positive Cartesian faces. Equating two names
-- keeps one free coordinate. Testing only 0 and 1 loses this case.
module Cartesian.FaceCases where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; act-dim; act-assoc; _·_;
  Face; const; at; meet; join; Holds; Cof; surface; diagonal; both; either)
open import Cartesian.Uniform using (World; world; env; generic; _⇒_; move; ren; base;
  keep; chain; to; Side; start; at-source)
open import Cartesian.Kripke using (carry)
open import Cartesian.Decision using (Decide)

private
  variable
    X I : Set

All : (I → Set) → Set
All P = ∀ i → P i

Search : Set → Set₁
Search I = (P : I → Set) → (∀ i → Dec (P i)) → All P ⊎ Σ I (λ i → ¬ P i)

private
  none : Search ⊥
  none _ _ = inl λ ()

  single : Search ⊤
  single P d with d tt
  ... | yes p = inl λ _ → p
  ... | no n = inr (tt , n)

  plus : ∀ {I J} → Search I → Search J → Search (I ⊎ J)
  plus a b P d with a (P ∘ inl) (λ i → d (inl i)) | b (P ∘ inr) (λ j → d (inr j))
  ... | inr (i , n) | _ = inr (inl i , n)
  ... | _ | inr (j , n) = inr (inr j , n)
  ... | inl p | inl q = inl λ { (inl i) → p i ; (inr j) → q j }

  times : ∀ {I} {J : I → Set} → Search I → (∀ i → Search (J i)) → Search (Σ I J)
  times {I} {J} a b P d with a (λ i → ∀ j → P (i , j)) each
    where
      each : ∀ i → Dec (∀ j → P (i , j))
      each i with b i (P ∘ (i ,_)) (λ j → d (i , j))
      ... | inl p = yes p
      ... | inr (j , n) = no λ q → n (q j)
  ... | inl p = inl λ { (i , j) → p i j }
  ... | inr (i , n) with b i (P ∘ (i ,_)) (λ j → d (i , j))
  ...   | inl p = abort (n p)
  ...   | inr (j , m) = inr ((i , j) , m)

Stable : (World X → Set) → Set₁
Stable P = ∀ {w v} → w ⇒ v → P w → P v

Point : (X → Dim X) → World X
Point = world _

-- Every solution downstream of the incoming substitution factors
-- through one of these finitely many actual solutions.
record Cases {X} (P : World X → Set) (δ : X → Dim X) : Set₁ where
  constructor cases
  field
    Index : Set
    search : Search Index
    point : Index → X → Dim X
    below : ∀ i → Point δ ⇒ Point (point i)
    valid : ∀ i → P (Point (point i))
    factor : ∀ {w} → Point δ ⇒ w → P w → Σ Index (λ i → Point (point i) ⇒ w)
open Cases public

private
  variable
    P Q : World X → Set
    δ : X → Dim X

  never : (∀ {w} → Point δ ⇒ w → P w → ⊥) → Cases P δ
  never n = cases ⊥ none (λ ()) (λ ()) (λ ()) (λ f p → abort (n f p))

  once : P (Point δ) → Cases P δ
  once {δ = δ} p = cases ⊤ single (λ _ → δ) (λ _ → keep _) (λ _ → p) (λ f _ → tt , f)

  union : Cases P δ → Cases Q δ → Cases (λ w → P w ⊎ Q w) δ
  union a b = cases _ (plus (search a) (search b))
    (λ { (inl i) → point a i ; (inr j) → point b j })
    (λ { (inl i) → below a i ; (inr j) → below b j })
    (λ { (inl i) → inl (valid a i) ; (inr j) → inr (valid b j) }) λ where
        f (inl p) → let i , g = factor a f p in inl i , g
        f (inr q) → let j , g = factor b f q in inr j , g

  intersect : Stable P → Cases P δ → (∀ σ → Cases Q σ) → Cases (λ w → P w × Q w) δ
  intersect stay a k = cases _ (times {J = λ i → Index (b i)} (search a) (λ i → search (b i)))
    (λ { (i , j) → point (b i) j })
    (λ { (i , j) → chain (below a i) (below (b i) j) })
    (λ { (i , j) → stay (below (b i) j) (valid a i) , valid (b i) j })
    λ f p → let i , g = factor a f (fst p)
                j , h = factor (b i) g (snd p)
            in (i , j) , h
    where b = λ i → k (point a i)

module Names {X} (eq : Decide X) where
  private
    -- Solve one equation at the current generic point. No occurs
    -- check is needed for coordinates consisting of just names and ends.
    replace : X → Dim X → X → Dim X
    replace x r y with eq y x
    ... | yes _ = r
    ... | no _ = var y

    hit : ∀ x r → replace x r x ≡ r
    hit x r with eq x x
    ... | yes _ = refl
    ... | no n = abort (n refl)

    fixed : ∀ x r → act-dim (replace x r) r ≡ r
    fixed x (end _) = refl
    fixed x (var y) with eq y x
    ... | yes _ = refl
    ... | no _ = refl

    through : ∀ {V} x r (ρ : X → Dim V) → ρ x ≡ act-dim ρ r → ∀ y → (ρ · replace x r) y ≡ ρ y
    through x r ρ h y with eq y x
    ... | yes refl = sym h
    ... | no _ = refl

    solves : ∀ (r s : Dim X) → (∀ {V} (ρ : X → Dim V) → act-dim ρ r ≡ act-dim ρ s → ⊥)
      ⊎ Σ (X → Dim X) (λ θ → (act-dim θ r ≡ act-dim θ s) ×
        (∀ {V} (ρ : X → Dim V) → act-dim ρ r ≡ act-dim ρ s → ∀ x → (ρ · θ) x ≡ ρ x))
    solves (var x) r = inr (replace x r , trans (hit x r) (sym (fixed x r)) , through x r)
    solves (end b) (var y) = inr (replace y (end b) , sym (hit y (end b)) ,
      (λ ρ h → through y (end b) ρ (sym h)))
    solves (end false) (end true) = inl λ _ ()
    solves (end true) (end false) = inl λ _ ()
    solves (end false) (end false) = inr (var , refl , (λ _ _ _ → refl))
    solves (end true) (end true) = inr (var , refl , (λ _ _ _ → refl))

    equal : ∀ (r s : Dim X) δ → Cases (Side (diagonal r s)) δ
    equal r s δ with solves (act-dim δ r) (act-dim δ s)
    ... | inl bad = never λ f p → bad (ren f)
      (trans (at-source f r) (trans p (sym (at-source f s))))
    ... | inr (θ , h , keeps) = cases ⊤ single (λ _ → θ · δ) (λ _ → move θ (λ _ → refl))
      (λ _ → trans (sym (act-assoc θ δ r)) (trans h (act-assoc θ δ s))) λ f p →
        let a = keeps (ren f) (trans (at-source f r) (trans p (sym (at-source f s))))
            drop : ∀ t → act-dim (ren f) (act-dim θ t) ≡ act-dim (ren f) t
            drop = λ { (end _) → refl ; (var x) → a x }
        in tt , move (ren f) (λ x → trans (drop (δ x)) (base f x))

    faces : (φ : Face X) → ∀ δ → Cases (Side (surface φ)) δ
    faces (const true) δ = once tt
    faces (const false) δ = never λ _ ()
    faces (at x b) δ = equal (var x) (end b) δ
    faces (meet p q) δ = intersect (λ f → carry f (surface p)) (faces p δ) (faces q)
    faces (join p q) δ = union (faces p δ) (faces q δ)

    build : (φ : Cof X) → ∀ δ → Cases (Side φ) δ
    build (surface p) = faces p
    build (diagonal r s) = equal r s
    build (both p q) δ = intersect (λ f → carry f p) (build p δ) (build q)
    build (either p q) δ = union (build p δ) (build q δ)

  cover : ∀ φ → Cases (Side φ) var
  cover φ = build φ var

  module Under (φ : Cof X) (T : World X → Set) (stay : Stable T) where
    private c = cover φ

    Checked = ∀ i → T (Point (point c i))
    Valid = ∀ w → Side φ w → T w
    Failure = Σ (X → Dim X) λ σ → Side φ (Point σ) × (¬ T (Point σ))

    sound : Checked → Valid
    sound ok w p = let i , f = factor c (to w) p in stay f (ok i)
    complete : Valid → Checked
    complete ok i = ok _ (valid c i)

    verify : (∀ σ → Dec (T (Point σ))) → Valid ⊎ Failure
    verify d with search c (λ i → T (Point (point c i))) (λ i → d (point c i))
    ... | inl ok = inl (sound ok)
    ... | inr (i , n) = inr (point c i , valid c i , n)
