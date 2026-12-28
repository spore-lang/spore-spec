{-# OPTIONS --safe --without-K #-}

-- The dependent exponential over a single transition. Applications
-- at both ends and the intervening path form ONE dependent sum.
-- Its path is data, even if the two applications coincide.
module Cartesian.Square where

open import Foundation
open import Cartesian.Faces using (end; Dim; act-dim)
open import Cartesian.Uniform
open import Cartesian.Transition
open import Cartesian.Dependent using (push)
open import Cartesian.Container using (IsSet)
open import Cartesian.RuntimeArrow using (module Runtime; module TraceLaws)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)

module Pi {i j} {A : Diagram i} (B : Payload A j) where
  Local : Bool → Set (i ⊔ j)
  Local s = (x : Obj A s) → Out B s x

  SquareAt : Local false → Local true → Set (i ⊔ j)
  SquareAt f g = ∀ x → send B x (f x) ≡ g (forward A x)

  record Cone : Set (i ⊔ j) where
    constructor cone
    field
      old : Local false
      new : Local true
      commutes : SquareAt old new
  open Cone public

  Code : Bool → Set (i ⊔ j)
  Code false = Cone
  Code true = Local true

  functions : Diagram (i ⊔ j)
  functions = diagram Code new

  call : ∀ s → Code s → Local s
  call false = old
  call true = id

  application : ∀ {s t} (p : s ≤ t) (a : Code s) {x y} (q : act A p x ≡ y) →
            route B p q (call s a x) ≡ call t (act functions p a) y
  application {false} {false} _ a refl = refl
  application {false} {true} _ a {x} refl = commutes a x
  application {true} {false} ()
  application {true} {true} _ a refl = refl

  -- Universal property in an arbitrary diagram of extra variables.
  -- Abstracting and reapplying preserves even the specified square.
  module Context (R : Rules) {k} (Z : Diagram k) where
    open Derived R using (funext)
    record Section : Set (i ⊔ j ⊔ k) where
      constructor section
      field
        left : Obj Z false → Local false
        right : Obj Z true → Local true
        square : ∀ z → SquareAt (left z) (right (forward Z z))
    open Section public

    record Map : Set (i ⊔ j ⊔ k) where
      constructor mapping
      field
        here-at : Obj Z false → Cone
        there-at : Obj Z true → Local true
        link-at : ∀ z → new (here-at z) ≡ there-at (forward Z z)
    open Map public

    curry : Section → Map
    here-at (curry h) z = cone (left h z) (right h (forward Z z)) (square h z)
    there-at (curry h) = right h
    link-at (curry h) z = refl

    uncurry : Map → Section
    left (uncurry g) z = old (here-at g z)
    right (uncurry g) = there-at g
    square (uncurry g) z = subst (SquareAt (old (here-at g z))) (link-at g z)
                                 (commutes (here-at g z))

    beta : ∀ h → uncurry (curry h) ≡ h
    beta h = refl

    eta : ∀ g → curry (uncurry g) ≡ g
    eta (mapping f g e) = restore (funext λ z → normalize (f z) (e z))
      where
        Pair : Obj Z false → Set (i ⊔ j)
        Pair z = Σ Cone λ c → new c ≡ g (forward Z z)
        normalize : ∀ {z} (c : Cone) (p : new c ≡ g (forward Z z)) →
          (cone (old c) (g (forward Z z)) (subst (SquareAt (old c)) p (commutes c)) , refl)
          ≡ (c , p)
        normalize {z} (cone a b h) p = match (g (forward Z z)) p
          where
            match : ∀ d (q : b ≡ d) → (cone a d (subst (SquareAt a) q h) , refl)
                                      ≡ (cone a b h , q)
            match _ refl = refl
        assemble : (∀ z → Pair z) → Map
        assemble x = mapping (λ z → fst (x z)) g (λ z → snd (x z))
        restore = cong assemble

  -- Arbitrary open boxes. Their caps and walls are whole cones,
  -- including the proof component, when the transition is still open.
  module Over {X} (P : Phase X) where
    object = line functions P
    structure : Laws object
    structure = laws functions P
    whole : Kan object
    whole = kan functions P

    module Reindex {Y} (δ : X → Dim Y) where
      new-fill = kan functions (change δ P)
      stable : Preserves (restriction δ object) whole new-fill
      stable = uniform functions P δ

      module Q = Pull {A = object} δ
      substitute : ∀ {r φ} (b : Tube object r φ) w t →
                   fill (whole b) (pull δ w) t ≡ fill (new-fill (Q.tube b)) w t
      substitute b w t = stable (Q.matches b) w {t} refl

-- Interpret a dependent family of programs on its two generic
-- fibres. The edge acts on the entire trace, including truncations.
module Programs (R : Rules) (S : Signature) (commands : IsSet (Command S))
                {i j} {A : Diagram i} (B : Payload A j) where
  module T = Runtime R S commands (family B at-zero)

  terminal : World ⊤
  terminal = world ⊤ (λ _ → end false)

  Trace : ∀ a → Obj A a → Set j
  Trace false = T.Trace generic (end false)
  Trace true = T.Trace terminal (end false)

  C : Payload A j
  Out C = Trace
  send C x = push T.computation (to terminal) {end false} refl {x} refl

  module Arrow = Pi C

  module Local {X} (P : Phase X) where
    module E = Arrow.Over P
    module U = Runtime R S commands (family B P)
    private
      module M = TraceLaws R S commands (family B at-zero) (family B P)

      copy : ∀ a x {v u y} → (Out B a x → Out B (state P v) y) → Trace a x → U.Trace v u y
      copy false x {v} {u} {y} g =
        M.M.lift {generic} {end false} {x} {v} {u} {y} g
      copy true x {v} {u} {y} g =
        M.M.lift {terminal} {end false} {x} {v} {u} {y} g

      post : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
             {x y} (p : res (line A P) f {t} e x ≡ y) a z (g : Out B a z → Out B (state P w) x) c →
             push U.computation f e p (copy a z {w} {t} {x} g c) ≡
             copy a z {v} {u} {y} (push (family B P) f {t} e p ∘ g) c
      post {w} f {t} e {x} p false z g =
        M.Post.exact {generic} {end false} {z} f {t} e {x} p g
      post {w} f {t} e {x} p true z g =
        M.Post.exact {terminal} {end false} {z} f {t} e {x} p g

      pre : ∀ {a b} (s : a ≤ b) {x y} (p : act A s x ≡ y) {v u z}
            (g : Out B b y → Out B (state P v) z) c →
            copy a x {v} {u} {z} (g ∘ route B s p) c ≡
            copy b y {v} {u} {z} g (route C s p c)
      pre {false} {false} s refl g c = refl
      pre {false} {true} s {x} refl {v} {u} {z} g c =
        M.Pre.exact {generic} {terminal} {v} (to terminal) {end false} refl {x} refl {u} {z} g c
      pre {true} {false} ()
      pre {true} {true} s refl g c = refl

      module N = TraceLaws R S commands (family B P) (family B at-zero)
      restore : ∀ a x {v u y} → (Out B (state P v) y → Out B a x) → U.Trace v u y → Trace a x
      restore false x {v} {u} {y} g =
        N.M.lift {v} {u} {y} {generic} {end false} {x} g
      restore true x {v} {u} {y} g =
        N.M.lift {v} {u} {y} {terminal} {end false} {x} g

      round : ∀ a x {v u y} (f : Out B a x → Out B (state P v) y) (g : Out B (state P v) y → Out B a x) →
              (∀ z → g (f z) ≡ z) → ∀ c →
              restore a x {v} {u} {y} g (copy a x {v} {u} {y} f c) ≡ c
      round false x {v} {u} {y} = M.Round.exact {generic} {end false} {x} {v} {u} {y}
      round true x {v} {u} {y} = M.Round.exact {terminal} {end false} {x} {v} {u} {y}

      back-at : ∀ a x {v u y} (g : Out B (state P v) y → Out B a x) (f : Out B a x → Out B (state P v) y) →
                (∀ z → f (g z) ≡ z) → ∀ c →
                copy a x {v} {u} {y} f (restore a x {v} {u} {y} g c) ≡ c
      back-at false x {v} {u} {y} = N.Round.exact {v} {u} {y} {generic} {end false} {x}
      back-at true x {v} {u} {y} = N.Round.exact {v} {u} {y} {terminal} {end false} {x}

    to-local : ∀ w t x → Trace (state P w) x → U.Trace w t x
    to-local w t x = copy (state P w) x {w} {t} {x} id

    from-local : ∀ w t x → U.Trace w t x → Trace (state P w) x
    from-local w t x = restore (state P w) x {w} {t} {x} id

    preserve : ∀ w t x c → from-local w t x (to-local w t x c) ≡ c
    preserve w t x = round (state P w) x {w} {t} {x} id id (λ _ → refl)

    recover : ∀ w t x c → to-local w t x (from-local w t x c) ≡ c
    recover w t x = back-at (state P w) x {w} {t} {x} id id (λ _ → refl)

    apply-at : ∀ w t → El E.object w t → ∀ x → U.Trace w t x
    apply-at w t a x = to-local w t x (Arrow.call (state P w) a x)

    commutes : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
               (a : El E.object w t) {x y} (p : res (line A P) f {t} e x ≡ y) →
               push U.computation f e p (apply-at w t a x) ≡ apply-at v u (res E.object f {t} e a) y
    commutes {w} {v} f {t} {u} e a {x} {y} p =
      trans (post f {t} e {x} p (state P w) x id old)
        (trans (pre (advance P f) {x} p {v} {u} {y} id old)
               (cong (copy (state P v) y {v} {u} {y} id)
                 (Arrow.application (advance P f) a {x} p)))
      where old = Arrow.call (state P w) a x
