{-# OPTIONS --safe --cubical=no-glue #-}

-- The dependent product on free diagrams of spaces. A generator
-- carries a path. The path itself must be preserved in both round trips.
module Cubical.FreeProduct where

open import Foundation hiding (here)
open import Cartesian.Descent using (Graph)
open import Cartesian.Free using (module Paths)
open import Cartesian.Higher using (Iso; iso)
open import Cartesian.Singular using (module Orders)
open import Cubical.Identity using (I; i0; i1; _∧_; ~_; primHComp; primComp; Path; PathP; constant)
open import Cubical.Kernel using (module Bridge)

module Product {a} (G : Graph a) where
  open Paths G
  private
    variable
      c d e : Vertex

  -- An edge may carry arbitrary data depending on its two ends.
  -- E.g. a path between computations, or a map between two types.
  record Relations {i} (A : Action i) (j h : Level) : Set (a ⊔ i ⊔ lsuc (j ⊔ h)) where
    field
      Y : ∀ c → F A c → Set j
      R : ∀ {c d} (f : Edge c d) x → Y c x → Y d (move A f x) → Set h
  open Relations public

  module Sections {i j h} {A : Action i} (D : Relations A j h) where
    record Cone (c : Vertex) : Set (a ⊔ i ⊔ j ⊔ h) where
      field
        answer : ∀ {d} (p : Walk c d) x → Y D d x
        along : ∀ {d e} (p : Walk c d) (f : Edge d e) x →
                R D f x (answer p x) (answer (p ∙ f ▹ stop) (move A f x))
    open Cone public

    functions : Action (a ⊔ i ⊔ j ⊔ h)
    F functions = Cone
    answer (move functions f h) p = answer h (f ▹ p)
    along (move functions f h) p = along h (f ▹ p)

    call : Cone c → ∀ x → Y D c x
    call g = answer g stop

    module Context {l} (Z : Action l) where
      record Body : Set (a ⊔ i ⊔ j ⊔ h ⊔ l) where
        field
          value : ∀ c → F Z c → ∀ x → Y D c x
          edge : ∀ {c d} (f : Edge c d) z x →
                 R D f x (value c z x) (value d (move Z f z) (move A f x))
      open Body public

      record Mapping : Set (a ⊔ i ⊔ j ⊔ h ⊔ l) where
        field
          local : ∀ c → F Z c → Cone c
          square : ∀ {c d} (f : Edge c d) z →
                   Path (move functions f (local c z)) (local d (move Z f z))
      open Mapping public

      curry : Body → Mapping
      answer (local (curry t) c z) {d} p x = value t d (run Z p z) x
      along (local (curry t) c z) stop f x = edge t f z x
      along (local (curry t) c z) (u ▹ p) f x = along (local (curry t) _ (move Z u z)) p f x
      square (curry t) f z = constant _

      -- r normalizes the map. s traverses the edge of that map.
      -- Extend the new target at s=1 back to its source at s=0,
      -- keeping the original square at r=0 and a constant one at r=1.
      private
        corner : ∀ {m} {Y : Set m} {x y z : Y} → Path x y → Path y z → I → I → Y
        corner p q r s = primHComp (λ t → λ where
          (r = i0) → p (~ (t ∧ (~ s)))
          (r = i1) → q i1
          (s = i1) → q r) (q r)

      module Normalize (m : Mapping) where
        point : ∀ (z : F Z c) (p : Walk c d) x →
                Path (answer (local m c z) p x) (call (local m d (run Z p z)) x)
        point z stop x = constant _
        point z (f ▹ p) x r =
          corner (λ s → answer (square m f z s) p x) (point (move Z f z) p x) r i0

        line : ∀ (f : Edge c d) z (p : Walk d e) x r →
               Path (point z (f ▹ p) x r) (point (move Z f z) p x r)
        line f z p x r s = corner (λ v → answer (square m f z v) p x) (point (move Z f z) p x) r s

        -- At the empty walk only the far endpoint has to change.
        -- At a longer walk BOTH ends and the entire intervening path
        -- vary. The two edge faces below keep those endpoints exact.
        here : ∀ (f : Edge c d) z x (r : I) →
               R D f x (call (local m c z) x) (point z (f ▹ stop) (move A f x) r)
        here {c} f z x r = primComp
          (λ t → R D f x (call (local m c z) x) (point z (f ▹ stop) (move A f x) (t ∧ r)))
          (λ t → λ { (r = i0) → along (local m c z) stop f x })
          (along (local m c z) stop f x)

        body : Body
        value body c z = call (local m c z)
        edge body f z x = here f z x i1

        private
          -- Extend along the same s as in corner, now relative to the
          -- two answers u=0,1 and to the two normalization faces r=0,1.
          extend : ∀ {v} (f : Edge c d) z (p : Walk d e) (g : Edge e v) x →
            PathP (λ r → R D g x (point (move Z f z) p x r)
                              (point (move Z f z) (p ∙ g ▹ stop) (move A g x) r))
                  (along (local m d (move Z f z)) p g x)
                  (along (local (curry body) d (move Z f z)) p g x) →
            (s : I) → PathP (λ r → R D g x (line f z p x r s)
                                        (line f z (p ∙ g ▹ stop) (move A g x) r s))
                            (along (square m f z s) p g x)
                            (along (local (curry body) d (move Z f z)) p g x)
          extend f z p g x k s r = primComp
            (λ t → R D g x (line f z p x r (~ (t ∧ (~ s))))
                           (line f z (p ∙ g ▹ stop) (move A g x) r (~ (t ∧ (~ s)))))
            (λ t → λ where
              (r = i0) → along (square m f z (~ (t ∧ (~ s)))) p g x
              (r = i1) → k i1
              (s = i1) → k r) (k r)

        witness : ∀ (z : F Z c) (p : Walk c d) (g : Edge d e) x →
                  PathP (λ r → R D g x (point z p x r)
                                    (point z (p ∙ g ▹ stop) (move A g x) r))
                        (along (local m c z) p g x) (along (local (curry body) c z) p g x)
        witness z stop g x r = here g z x r
        witness z (f ▹ p) g x r = extend f z p g x (witness (move Z f z) p g x) i0 r

        normalize : Path m (curry body)
        answer (local (normalize r) c z) p x = point z p x r
        along (local (normalize r) c z) p f x = witness z p f x r
        answer (square (normalize r) f z s) p x = line f z p x r s
        along (square (normalize r) f z s) p g x =
          extend f z p g x (witness (move Z f z) p g x) s r

      uncurry : Mapping → Body
      uncurry = Normalize.body

      eta : ∀ m → curry (uncurry m) ≡ m
      eta m = sym (Bridge.path-to-id (Normalize.normalize m))

      -- When the square is constant, slide the extension back to
      -- s=1. This gives a path to the specified edge of the body.
      beta-path : ∀ b → Path (uncurry (curry b)) b
      value (beta-path b s) = value b
      edge (beta-path b s) {c} f z x = primComp
        (λ t → R D f x (value b c z x) (Normalize.line (curry b) f z stop (move A f x) t s))
        (λ t → λ { (s = i1) → edge b f z x }) (edge b f z x)

      beta : ∀ b → uncurry (curry b) ≡ b
      beta b = Bridge.path-to-id (beta-path b)

      adjunction : Iso Body Mapping
      adjunction = iso curry uncurry beta eta

      module Higher = Orders adjunction

  module Pi {i j} {A : Action i} (D : Over A j) where
    answers : Relations A j j
    Y answers = B D
    R answers f x y z = Path (push D f x y) z

    open Sections answers public

    -- An edge-by-edge path for a composite, with no request for
    -- a separately chosen naturality witness on each composite.
    application : ∀ (p : Walk c d) (g : Cone c) x →
                  Path (convey D p x (call g x)) (call (run functions p g) (run A p x))
    application stop g x = constant (call g x)
    application (f ▹ p) g x r = primHComp (λ s → λ where
      (r = i0) → convey D (f ▹ p) x (call g x)
      (r = i1) → application p (move functions f g) (move A f x) s)
      (convey D p (move A f x) (along g stop f x r))

  terminal : Action lzero
  F terminal _ = ⊤
  move terminal _ _ = tt
