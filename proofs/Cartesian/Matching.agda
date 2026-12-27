{-# OPTIONS --safe --without-K #-}

-- Finite towers of matching objects. A stage may contain any
-- small space of independent sites. Every new site has a unique
-- projection to each lower site, along ALL intermediate routes.
module Cartesian.Matching where

open import Foundation
open import Cartesian.Strings using (Base)
open import Cartesian.Directed using (Diagram; Val; send; unchanged; twice)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; rebase)
open import Cartesian.Singular using (module Orders)

private
  variable
    i j k : Level

record One (i : Level) : Set i where
  constructor only

data Frame : Set₁ where
  empty : Frame
  layer : Frame → Set → Frame

-- G is the space of compatible choices on the entire frame.
-- At a new site u an extension is indexed by ONE such choice.
Obj : Frame → (i : Level) → Set (lsuc i)
G : (C : Frame) → Obj C i → Set i
Obj empty i = One (lsuc i)
Obj (layer C J) i = Σ (Obj C i) λ A → J → G C A → Set i
G {i} empty _ = One i
G (layer C J) (A , H) = Σ (G C A) λ x → ∀ u → H u x

-- A map gives a compatible lower map and the map of each
-- extension over its image. The local maps need not be invertible.
Map : (C : Frame) → Obj C i → Obj C j → Set (i ⊔ j)
act : (C : Frame) {A : Obj C i} {B : Obj C j} → Map C A B → G C A → G C B
Map {i} {j} empty _ _ = One (i ⊔ j)
Map (layer C J) (A , H) (B , K) =
  Σ (Map C A B) λ f → ∀ u x → H u x → K u (act C {A = A} {B = B} f x)
act empty _ _ = only
act (layer C J) {A = A , H} {B , K} (f , h) (x , a) =
  act C {A = A} {B = B} f x , λ u → h u x (a u)

-- The universe itself is an object. A new code specifies the
-- fibre of extensions over each element of the decoded boundary.
U : (C : Frame) (i : Level) → Obj C (lsuc i)
realize : (C : Frame) (i : Level) → G C (U C i) → Obj C i
classifies : (C : Frame) (i : Level) → Iso (G C (U C i)) (Obj C i)
U empty i = only
U (layer C J) i = U C i , λ _ z → G C (realize C i z) → Set i
realize C i = encode (classifies C i)
classifies empty i = iso (λ _ → only) (λ _ → only) (λ _ → refl) (λ _ → refl)
classifies (layer C J) i = rebase (classifies C i) (λ A → J → G C A → Set i)

-- A displayed type is a map into this same universe.
Over : (C : Frame) → Obj C i → (j : Level) → Set (i ⊔ lsuc j)
Over C A j = Map C A (U C j)

Fibre : (C : Frame) (A : Obj C i) (j : Level) → Over C A j → G C A → Set j
Fibre C A j D x = G C (realize C j (act C {A = A} {B = U C j} D x))

-- The local component of a function must extend the one
-- compatible lower function at every matching argument.
Pi : (C : Frame) (A : Obj C i) (j : Level) → Over C A j → Obj C (i ⊔ j)
apply : (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) →
        G C (Pi C A j D) → (x : G C A) → Fibre C A j D x
Pi empty _ _ _ = only
Pi (layer C J) (A , H) j (D , V) = Pi C A j D ,
  λ u f → ∀ x a → V u x a (apply C A j D f x)
apply empty _ _ _ _ _ = only
apply (layer C J) (A , H) j (D , V) (f , h) (x , a) =
  apply C A j D f x , λ u → h u x (a u)

-- Independent description of a body in a context Z with a
-- further A-variable. The image of its lower part is used at the
-- next layer, so abstraction need not discard any matching data.
Body : (C : Frame) (Z : Obj C k) (A : Obj C i) (j : Level) → Over C A j → Set (k ⊔ i ⊔ j)
abstracts : (C : Frame) (Z : Obj C k) (A : Obj C i) (j : Level) (D : Over C A j) →
            Iso (Body C Z A j D) (Map C Z (Pi C A j D))
evaluate : (C : Frame) (Z : Obj C k) (A : Obj C i) (j : Level) (D : Over C A j) →
           Body C Z A j D → G C Z → (x : G C A) → Fibre C A j D x

Body {k} {i} empty _ _ j _ = One (k ⊔ i ⊔ j)
Body (layer C J) (Z , W) (A , H) j (D , V) =
  Σ (Body C Z A j D) λ b → ∀ u z → W u z → ∀ x a → V u x a (evaluate C Z A j D b z x)

evaluate C Z A j D b z =
  apply C A j D (act C {A = Z} {B = Pi C A j D} (encode (abstracts C Z A j D) b) z)

abstracts empty _ _ _ _ = iso id id (λ _ → refl) (λ _ → refl)
abstracts (layer C J) (Z , W) (A , H) j (D , V) = rebase (abstracts C Z A j D)
  (λ f → ∀ u z → W u z → ∀ x a →
    V u x a (apply C A j D (act C {A = Z} {B = Pi C A j D} f z) x))

-- This checks that evaluation actually uses the corresponding
-- local component of the independently supplied body.
local-β : ∀ (C : Frame) {J} (Z : Obj (layer C J) k) (A : Obj (layer C J) i)
          (j : Level) (D : Over (layer C J) A j) (b : Body (layer C J) Z A j D)
          (z : G (layer C J) Z) (x : G (layer C J) A) u →
          snd (evaluate (layer C J) Z A j D b z x) u ≡
          snd b u (fst z) (snd z u) (fst x) (snd x u)
local-β C Z A j D b z x u = refl

module Cells {k i} (C : Frame) (Z : Obj C k) (A : Obj C i) (j : Level) (D : Over C A j) =
  Orders (abstracts C Z A j D)

-- The actual commuting indexing category, with the different routes
-- identified. Sites in the same layer can be related by higher paths.
Site : Frame → Set
Site empty = ⊥
Site (layer C J) = Site C ⊎ J

Hom : (C : Frame) → Site C → Site C → Set
Hom empty ()
Hom (layer C J) (inl p) (inl q) = Hom C p q
Hom (layer C J) (inl p) (inr v) = ⊥
Hom (layer C J) (inr u) (inl q) = ⊤
Hom (layer C J) (inr u) (inr v) = u ≡ v

stay : (C : Frame) (p : Site C) → Hom C p p
stay empty ()
stay (layer C J) (inl p) = stay C p
stay (layer C J) (inr _) = refl

join : (C : Frame) (p q r : Site C) → Hom C p q → Hom C q r → Hom C p r
join empty ()
join (layer C J) (inl p) (inl q) (inl r) = join C p q r
join (layer C J) (inl p) (inl q) (inr _) _ ()
join (layer C J) (inl p) (inr _) _ ()
join (layer C J) (inr _) (inl q) (inl r) _ _ = tt
join (layer C J) (inr _) (inl q) (inr _) _ ()
join (layer C J) (inr _) (inr _) (inl r) _ _ = tt
join (layer C J) (inr _) (inr _) (inr _) = trans

private
  left : (C : Frame) (p q : Site C) (f : Hom C p q) → join C p p q (stay C p) f ≡ f
  left empty ()
  left (layer C J) (inl p) (inl q) = left C p q
  left (layer C J) (inl p) (inr _) ()
  left (layer C J) (inr _) (inl _) _ = refl
  left (layer C J) (inr _) (inr _) _ = refl

  right : (C : Frame) (p q : Site C) (f : Hom C p q) → join C p q q f (stay C q) ≡ f
  right empty ()
  right (layer C J) (inl p) (inl q) = right C p q
  right (layer C J) (inl p) (inr _) ()
  right (layer C J) (inr _) (inl _) _ = refl
  right (layer C J) (inr _) (inr _) refl = refl

  assoc : (C : Frame) (p q r s : Site C) (f : Hom C p q) (g : Hom C q r) (h : Hom C r s) →
          join C p r s (join C p q r f g) h ≡ join C p q s f (join C q r s g h)
  assoc empty ()
  assoc (layer C J) (inl p) (inl q) (inl r) (inl s) = assoc C p q r s
  assoc (layer C J) (inl _) (inl _) (inl _) (inr _) _ _ ()
  assoc (layer C J) (inl _) (inl _) (inr _) _ _ ()
  assoc (layer C J) (inl _) (inr _) _ _ ()
  assoc (layer C J) (inr _) _ (inl _) (inr _) _ _ ()
  assoc (layer C J) (inr _) (inl _) (inr _) _ _ ()
  assoc (layer C J) (inr _) (inr _) (inr _) (inr _) refl _ _ = refl
  assoc (layer C J) (inr _) (inl _) (inl _) (inl _) _ _ _ = refl
  assoc (layer C J) (inr _) (inr _) (inl _) (inl _) _ _ _ = refl
  assoc (layer C J) (inr _) (inr _) (inr _) (inl _) _ _ _ = refl

category : Frame → Base lzero lzero
Base.Point (category C) = Site C
Base.Hom (category C) = Hom C
Base.unit (category C) = stay C
Base._∙_ (category C) {p} {q} {r} = join C p q r
Base.left (category C) {p} {q} = left C p q
Base.right (category C) {p} {q} = right C p q
Base.assoc (category C) {p} {q} {r} {s} = assoc C p q r s

-- At a single site the boundary is part of the value. In particular
-- a top element projects to both sides of a diamond at their shared tip.
AtSite : (C : Frame) → Obj C i → Site C → Set i
AtSite empty _ ()
AtSite (layer C J) (A , H) (inl p) = AtSite C A p
AtSite (layer C J) (A , H) (inr u) = Σ (G C A) (H u)

read : (C : Frame) (A : Obj C i) (p : Site C) → G C A → AtSite C A p
read empty _ ()
read (layer C J) (A , H) (inl p) (x , xs) = read C A p x
read (layer C J) (A , H) (inr u) (x , xs) = x , xs u

project : (C : Frame) (A : Obj C i) (p q : Site C) → Hom C p q → AtSite C A p → AtSite C A q
project empty _ ()
project (layer C J) (A , H) (inl p) (inl q) = project C A p q
project (layer C J) _ (inl _) (inr _) ()
project (layer C J) (A , H) (inr _) (inl q) _ (x , _) = read C A q x
project (layer C J) _ (inr _) (inr _) refl x = x

compatible : ∀ (C : Frame) (A : Obj C i) (p q : Site C) (f : Hom C p q) x →
             project C A p q f (read C A p x) ≡ read C A q x
compatible empty _ ()
compatible (layer C J) (A , H) (inl p) (inl q) f (x , _) = compatible C A p q f x
compatible (layer C J) _ (inl _) (inr _) ()
compatible (layer C J) _ (inr _) (inl _) _ _ = refl
compatible (layer C J) _ (inr _) (inr _) refl _ = refl

private
  unit : ∀ (C : Frame) (A : Obj C i) (p : Site C) x → project C A p p (stay C p) x ≡ x
  unit empty _ ()
  unit (layer C J) (A , H) (inl p) = unit C A p
  unit (layer C J) _ (inr _) _ = refl

  comp : ∀ (C : Frame) (A : Obj C i) (p q r : Site C) (f : Hom C p q) (g : Hom C q r) x →
         project C A q r g (project C A p q f x) ≡ project C A p r (join C p q r f g) x
  comp empty _ ()
  comp (layer C J) (A , H) (inl p) (inl q) (inl r) = comp C A p q r
  comp (layer C J) _ (inl _) (inl _) (inr _) _ ()
  comp (layer C J) _ (inl _) (inr _) _ ()
  comp (layer C J) (A , H) (inr _) (inl q) (inl r) _ g (x , _) = compatible C A q r g x
  comp (layer C J) _ (inr _) (inl _) (inr _) _ ()
  comp (layer C J) _ (inr _) (inr _) (inl _) refl _ _ = refl
  comp (layer C J) _ (inr _) (inr _) (inr _) refl _ _ = refl

diagram : (C : Frame) {Θ : Set k} → (Θ → Obj C i) → Diagram (category C) Θ i
Val (diagram C A) p θ = AtSite C (A θ) p
send (diagram C A) {p} {q} f θ = project C (A θ) p q f
unchanged (diagram C A) p θ = unit C (A θ) p
twice (diagram C A) {p} {q} {r} f g θ = comp C (A θ) p q r f g

-- At a single site, an element of the universe classifies a family
-- of possible local values, including all lower choices.
Member : (C : Frame) (A : Obj C i) (j : Level) → Over C A j →
         (p : Site C) → AtSite C A p → Set j
Member empty _ _ _ ()
Member (layer C J) (A , H) j (D , V) (inl p) = Member C A j D p
Member (layer C J) (A , H) j (D , V) (inr u) (x , a) = Σ (Fibre C A j D x) (V u x a)

at-argument : (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j)
              (p : Site C) (x : G C A) → Fibre C A j D x → Member C A j D p (read C A p x)
at-argument empty _ _ _ ()
at-argument (layer C J) (A , H) j (D , V) (inl p) (x , _) (y , _) = at-argument C A j D p x y
at-argument (layer C J) _ j _ (inr u) _ (y , h) = y , h u

call : (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) (p : Site C) →
       AtSite C (Pi C A j D) p → (x : AtSite C A p) → Member C A j D p x
call empty _ _ _ ()
call (layer C J) (A , H) j (D , V) (inl p) = call C A j D p
call (layer C J) (A , H) j (D , V) (inr u) (f , h) (x , a) = apply C A j D f x , h x a

along : (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) (p q : Site C)
        (f : Hom C p q) (x : AtSite C A p) →
        Member C A j D p x → Member C A j D q (project C A p q f x)
along empty _ _ _ ()
along (layer C J) (A , H) j (D , V) (inl p) (inl q) = along C A j D p q
along (layer C J) _ _ _ (inl _) (inr _) ()
along (layer C J) (A , H) j (D , V) (inr _) (inl q) _ (x , _) (y , _) = at-argument C A j D q x y
along (layer C J) _ _ _ (inr _) (inr _) refl _ = id

read-call : ∀ (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) (p : Site C) g x →
            call C A j D p (read C (Pi C A j D) p g) (read C A p x) ≡
            at-argument C A j D p x (apply C A j D g x)
read-call empty _ _ _ ()
read-call (layer C J) (A , H) j (D , V) (inl p) (g , _) (x , _) = read-call C A j D p g x
read-call (layer C J) _ _ _ (inr _) _ _ = refl

call-step : ∀ (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) (p q : Site C)
            (f : Hom C p q) g x →
            call C A j D q (project C (Pi C A j D) p q f g) (project C A p q f x) ≡
            along C A j D p q f x (call C A j D p g x)
call-step empty _ _ _ ()
call-step (layer C J) (A , H) j (D , V) (inl p) (inl q) = call-step C A j D p q
call-step (layer C J) _ _ _ (inl _) (inr _) ()
call-step (layer C J) (A , H) j (D , V) (inr _) (inl q) _ (g , _) (x , _) = read-call C A j D q g x
call-step (layer C J) _ _ _ (inr _) (inr _) refl _ _ = refl

-- A universe element at a site decodes with exactly the matching
-- object at that site. Decoding commutes with projection.
El : (C : Frame) (j : Level) (p : Site C) → AtSite C (U C j) p → Set j
El empty _ ()
El (layer C J) j (inl p) = El C j p
El (layer C J) j (inr u) (z , h) = Σ (G C (realize C j z)) h

decode-read : ∀ (C : Frame) (j : Level) (p : Site C) z →
              El C j p (read C (U C j) p z) ≡ AtSite C (realize C j z) p
decode-read empty _ ()
decode-read (layer C J) j (inl p) (z , _) = decode-read C j p z
decode-read (layer C J) j (inr u) z = refl

classify : (C : Frame) (j : Level) → Obj C j → (p : Site C) → AtSite C (U C j) p
classify C j A p = read C (U C j) p (decode (classifies C j) A)

decode-code : ∀ (C : Frame) (j : Level) (A : Obj C j) p → El C j p (classify C j A p) ≡ AtSite C A p
decode-code C j A p =
  trans (decode-read C j p _) (cong (λ T → AtSite C T p) (forth (classifies C j) A))

-- Action on a site, including the entire matching component.
map-at : (C : Frame) (A : Obj C i) (B : Obj C j) → Map C A B →
         (p : Site C) → AtSite C A p → AtSite C B p
map-at empty _ _ _ ()
map-at (layer C J) (A , H) (B , K) (f , h) (inl p) = map-at C A B f p
map-at (layer C J) (A , H) (B , K) (f , h) (inr u) (x , a) =
  act C {A = A} {B = B} f x , h u x a

over-code : ∀ (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) (p : Site C) x →
            El C j p (map-at C A (U C j) D p x) ≡ Member C A j D p x
over-code empty _ _ _ ()
over-code (layer C J) (A , H) j (D , V) (inl p) = over-code C A j D p
over-code (layer C J) _ j _ (inr u) x = refl
