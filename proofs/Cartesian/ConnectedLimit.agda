{-# OPTIONS --safe --without-K #-}

-- A polynomial with a discrete space of shapes preserves connected
-- graph limits. Keep the comparison on EACH edge, including loops.
module Cartesian.ConnectedLimit where

open import Foundation hiding (map)
open import Cartesian.Container using (IsSet)
open import Cartesian.Descent hiding (root; join)
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; compose; rebase; paths)
open import PathRules using (Rules; module Derived)

private
  variable
    i j k l : Level

-- Change an entire family of fibres without changing its base.
over : ∀ {X : Set i} {A : X → Set j} {B : X → Set k} →
       (∀ x → Iso (A x) (B x)) → Iso (Σ X A) (Σ X B)
encode (over e) (x , a) = x , encode (e x) a
decode (over e) (x , b) = x , decode (e x) b
back (over e) (x , a) = cong (x ,_) (back (e x) a)
forth (over e) (x , b) = cong (x ,_) (forth (e x) b)

-- Both endpoints and the path in the fibre are retained.
components : ∀ {X : Set i} {A : X → Set j} (a b : Σ X A) →
             Iso (Σ (fst a ≡ fst b) λ p → subst A p (snd a) ≡ snd b) (a ≡ b)
encode (components (x , u) (.x , .u)) (refl , refl) = refl
decode (components a .a) refl = refl , refl
back (components (x , u) (.x , .u)) (refl , refl) = refl
forth (components a .a) refl = refl

adjust : ∀ {X : Set i} {a b c d : X} → a ≡ c → b ≡ d → Iso (a ≡ b) (c ≡ d)
adjust refl refl = iso id id (λ _ → refl) (λ _ → refl)

module Laws (R : Rules) where
  open Derived R using (funext)
  open Functions R using (module Paths)

  each : ∀ {X : Set i} {A : X → Set j} {B : X → Set k} →
         (∀ x → Iso (A x) (B x)) → Iso (∀ x → A x) (∀ x → B x)
  encode (each e) f x = encode (e x) (f x)
  decode (each e) g x = decode (e x) (g x)
  back (each e) f = funext λ x → back (e x) (f x)
  forth (each e) g = funext λ x → forth (e x) (g x)

  pointwise : ∀ {X : Set i} {A : X → Set j} (f g : ∀ x → A x) →
              Iso (∀ x → f x ≡ g x) (f ≡ g)
  encode (pointwise f g) p = fst (Paths.realize f p)
  decode (pointwise f g) = Paths.point f
  back (pointwise f g) p = funext (snd (Paths.realize f p))
  forth (pointwise f g) e = Paths.unique f _ _ (snd (Paths.realize f (Paths.point f e)))

  module Polynomial (S : Set) (small : IsSet S) (L : S → Set) where
    P : Set i → Set i
    P X = Σ S λ s → L s → X

    module For {i j} {G : Graph i} (conn : Connected G) (D : Diagram G j) where
      open Connected conn using (root; join)
      open Graph G using () renaming (Vertex to V; Edge to E)
      open Diagram D using () renaming (Obj to X; Face to Y; out to u; into to v)
      map : Diagram G j
      Obj map a = P (X a)
      Face map e = P (Y e)
      out map e (s , x) = s , u e ∘ x
      into map e (s , x) = s , v e ∘ x

      -- The only use of connectedness is in this discrete limit.
      private
        base : Diagram G lzero
        Obj base _ = S
        Face base _ = S
        out base _ = id
        into base _ = id
        concrete : Concrete base
        objects concrete _ = small
        faces concrete _ = small

      constant : Iso S (Limit base)
      encode constant s = (λ _ → s) , λ _ _ _ → refl
      decode constant (σ , _) = σ root
      back constant _ = refl
      forth constant (σ , e) = Sets.For.ext R concrete {encode constant (σ root)} {σ , e}
        (λ a → sym (join σ (λ {a} {b} → e a b) a))

      Answers : (V → S) → Set (i ⊔ j)
      Answers σ = ∀ a → L (σ a) → X a

      CompatibleAt : ∀ (σ : V → S) → Answers σ → ∀ a b (e : E a b) → σ a ≡ σ b → Set j
      CompatibleAt σ f a b e p = subst (λ s → L s → Y e) p (u e ∘ f a) ≡ v e ∘ f b

      Labels : Limit base → Set (i ⊔ j)
      Labels (σ , h) = Σ (Answers σ) λ f → ∀ a b e → CompatibleAt σ f a b e (h a b e)

      -- Move the two independent first components outside the
      -- product of dependent pairs. These exchanges compute by eta.
      private
        Edges : (z : Σ (V → S) Answers) → Set (i ⊔ j)
        Edges (σ , f) = ∀ a b e → Σ (σ a ≡ σ b) (CompatibleAt σ f a b e)

        separate : Iso (Σ (Limit base) Labels) (Σ (Σ (V → S) Answers) Edges)
        encode separate ((σ , h) , f , q) = (σ , f) , λ a b e → h a b e , q a b e
        decode separate ((σ , f) , r) =
          (σ , (λ a b e → fst (r a b e))) , f , λ a b e → snd (r a b e)
        back separate _ = refl
        forth separate _ = refl

        nodes : Iso (Σ (V → S) Answers) (∀ a → P (X a))
        encode nodes (σ , f) a = σ a , f a
        decode nodes g = (λ a → fst (g a)) , λ a → snd (g a)
        back nodes _ = refl
        forth nodes _ = refl

        edges : ∀ z → Iso (Edges z) (Compatible map (encode nodes z))
        edges z = each λ a → each λ b → each λ e →
          components (out map e (encode nodes z a)) (into map e (encode nodes z b))

      assemble : Iso (Σ (Limit base) Labels) (Limit map)
      assemble = compose separate (compose (over edges) (rebase nodes (Compatible map)))

      private
        Tables : S → Set (i ⊔ j)
        Tables s = Σ (Answers (λ _ → s)) λ f → ∀ a b (e : E a b) r → u e (f a r) ≡ v e (f b r)

        tables : ∀ s → Iso (L s → Limit D) (Tables s)
        encode (tables s) g = (λ a r → fst (g r) a) , λ a b e r → snd (g r) a b e
        decode (tables s) (f , q) r = (λ a → f a r) , λ a b e → q a b e r
        back (tables s) _ = refl
        forth (tables s) _ = refl

        collected : ∀ s → Iso (L s → Limit D) (Labels (encode constant s))
        collected s = compose (tables s) (over λ f → each λ a → each λ b → each λ e →
          pointwise (u e ∘ f a) (v e ∘ f b))

      whole : Iso (P (Limit D)) (Limit map)
      whole = compose (over collected) (compose (rebase constant Labels) assemble)

      at-vertex : ∀ s h a → fst (encode whole (s , h)) a ≡ (s , λ r → fst (h r) a)
      at-vertex s h a = refl

      -- Conjugate a naturally represented operation. Adjust both
      -- ends of the path, not just the values at the vertices.
      module Via (T : ∀ {l} → Set l → Set l)
                 (lift : ∀ {l k} {A : Set l} {B : Set k} → (A → B) → T A → T B)
                 (rep : ∀ {l} (A : Set l) → Iso (T A) (P A))
                 (law : ∀ {l k} {A : Set l} {B : Set k} (f : A → B) z →
                   encode (rep B) (lift f z) ≡ (fst (encode (rep A) z) , f ∘ snd (encode (rep A) z)))
                 where
        lifted : Diagram G j
        Obj lifted a = T (X a)
        Face lifted e = T (Y e)
        out lifted e = lift (u e)
        into lifted e = lift (v e)

        private
          values : Iso (∀ a → T (X a)) (∀ a → P (X a))
          values = each λ a → rep (X a)
          fits : ∀ z → Iso (Compatible lifted z) (Compatible map (encode values z))
          fits z = each λ a → each λ b → each λ e → compose
            (paths (rep (Y e)) (lift (u e) (z a)) (lift (v e) (z b)))
            (adjust (law (u e) (z a)) (law (v e) (z b)))

        compare : Iso (Limit lifted) (Limit map)
        compare = compose (over fits) (rebase values (Compatible map))

        result : Iso (T (Limit D)) (Limit lifted)
        result = compose (rep (Limit D)) (compose whole
          (iso (decode compare) (encode compare) (forth compare) (back compare)))

        get : ∀ a → Limit D → X a
        get a x = fst x a
        project : ∀ z a → fst (encode result z) a ≡ lift (get a) z
        project z a = trans (cong (decode (rep (X a))) (sym (law (get a) z)))
                            (back (rep (X a)) (lift (get a) z))

        -- Use the actual projections as the vertex part, transporting
        -- the entire edge family along their comparison.
        read : T (Limit D) → Limit lifted
        fst (read z) a = lift (get a) z
        snd (read z) = subst (Compatible lifted) (funext (project z)) (snd (encode result z))

        compare-read : ∀ z → encode result z ≡ read z
        compare-read z = encode (components (encode result z) (read z)) (funext (project z) , refl)

        exact : Iso (T (Limit D)) (Limit lifted)
        exact = iso read (decode result)
          (λ z → trans (cong (decode result) (sym (compare-read z))) (back result z))
          (λ x → trans (sym (compare-read (decode result x))) (forth result x))
