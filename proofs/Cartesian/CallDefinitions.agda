{-# OPTIONS --safe --without-K --two-level #-}

-- Interpret the same declarations used by the readback examples.
-- Each schema works for every caller, choice of explicit arguments,
-- expected type, and face. Index evidence may be a variable.
module Cartesian.CallDefinitions where

open import Cartesian.CallReplay
open import Evidence.Decision using (nat?)
open import Cartesian.Decision using (decided; and?)
open import Kernel.Elaboration nat? using (module Return; module InContext)
open import Kernel.Spine using (parameter; type-arg; instantiates; indexed)
import Cartesian.ListCall as L
import Model as M
import Syntax as K
open K using (_▻_; _[_]; _⟨_⟩; _≈_; chain; rev; extend; extend-wk; ident; wk; lam; top; Id; U)

sort = rigid type
self : Pattern → Pattern
self x = rigid id-type ∗ meta 0 ∗ x ∗ x

empty-list = program (fn (sort ∷ []) [] (rigid list ∗ meta 0)) empty

-- build[A : Type, B : Type](x : A, p : Id[A,x,x]) -> List[B] { [] }
build = program (fn (sort ∷ sort ∷ []) (meta 0 ∷ self (prior 0) ∷ []) (rigid list ∗ meta 1)) empty
-- recall[A : Type, x : A](p : Id[A,x,x]) -> A { x }
recall = program (fn (sort ∷ meta 0 ∷ []) (self (meta 1) ∷ []) (meta 0)) (use 1)

-- forward[A : Type](x : A, p : Id[A,x,x]) -> Id[A,x,x] { p }
forward = program (fn (sort ∷ []) (meta 0 ∷ self (prior 0) ∷ []) (self (prior 0))) (use 0)

-- pick[A : Type, x : A]() -> A { x }
pick = program (fn (sort ∷ meta 0 ∷ []) [] (meta 0)) (use 0)

private
  elt : Code → Code
  elt (_ ∙ a) = a
  elt a = a

module Empty {g i} {Γ : K.Ctx g} (class : Code → Choice Code) (T : Code → K.Ty Γ i) where
  decode = λ t → M.interpret (K.List (T (elt t)))
  open InContext class decode public
  schema : Implements empty-list ident (L.empty {Γ = Γ} {i = i})
  schema = bind (λ u _ → type-arg ident (T u)) λ u _ →
    end (Return.nil (instantiates ident (T u))) (λ t eq → cong decode (inj eq))
  open Given empty-list schema public

-- Choose a decoded type only after checking the two syntactic
-- classifiers. Uniqueness is required of that check, not of Id.
private
  module Chosen {i} {V : Set i} {P : Set} (unique : ∀ (a b : P) → a ≡ b)
      (read : P → V) (invalid : V) where
    get : Dec P → V
    get (yes p) = read p
    get (no _) = invalid

    agrees : ∀ p d → read p ≡ get d
    agrees p (yes q) = cong read (unique p q)
    agrees p (no bad) = abort (bad p)

module Definitions {g i} {Γ : K.Ctx g} (class : Code → Choice Code)
    (T : Code → K.Ty Γ i)
    (value : ∀ u → hit type ≡ class u → ∀ x → hit u ≡ class x → K.Tm Γ (T u))
    (proof : ∀ u k x h q → hit (id-type ∙ u ∙ x ∙ x) ≡ class q →
      K.Tm Γ (Id (value u k x h) (value u k x h))) where

  private
    -- A conversion of the value changes both endpoints of the next
    -- domain. Use that very conversion when supplying the proof.
    domain-id : ∀ {j} {Δ : K.Ctx j} {A : K.Ty Δ i} (σ : K.Sub Γ Δ)
      u (p : A [ σ ] ≈ T u) (v : K.Tm Γ (T u)) →
      Id top top [ extend σ (K.cast (rev p) v) ] ≈ Id v v
    domain-id σ u p v = chain (indexed σ _) (rev (K.Id-cast (rev p)))

    argument : ∀ {j} {Δ : K.Ctx j} {A : K.Ty Δ i} (σ : K.Sub Γ Δ)
      u (p : A [ σ ] ≈ T u) k x h q e →
      K.Tm Γ (Id top top [ extend σ (K.cast (rev p) (value u k x h)) ])
    argument σ u p k x h q e = K.cast
      (rev (domain-id σ u p _)) (proof u k x h q e)

  -- B is an independent formal type. Its decoder is needed even
  -- when no value of that type is present in the caller.
  module Build (element : Code → K.Ty Γ i) where
    decode = λ t → M.interpret (K.List (element (elt t)))
    open InContext class decode public
    A : K.Ty (Γ ▻ U i ▻ U i) i
    A = parameter [ wk ]
    B : K.Ty (Γ ▻ U i ▻ U i) i
    B = parameter

    definition : K.Tm Γ (K.Π (U i) (K.Π (U i)
      (K.Π A (K.Π (Id top top) (K.List (B [ wk ] [ wk ]))))))
    definition = lam (lam (lam (lam K.nil)))

    σ₁ = λ u → extend ident (type-arg ident (T u))
    σ₂ = λ u v → extend (σ₁ u) (type-arg (σ₁ u) (element v))
    first : ∀ u v → A [ σ₂ u v ] ≈ T u
    first u v = chain (extend-wk (σ₁ u) _ parameter) (instantiates ident (T u))

    schema : Implements build ident definition
    schema = bind (λ u _ → type-arg ident (T u)) λ u k →
      bind (λ v _ → type-arg (σ₁ u) (element v)) λ v _ →
      bind (λ x h → K.cast (rev (first u v)) (value u (snd k) x (snd h))) λ x h →
      bind (λ q e → argument (σ₂ u v) u (first u v) (snd k) x (snd h) q (snd e)) λ q e →
      end (Return.nil (chain (extend-wk _ _ (B [ wk ]))
        (chain (extend-wk _ _ B) (instantiates (σ₁ u) (element v)))))
        (λ t eq → cong (λ a → M.interpret (K.List (element (elt a)))) (inj eq))

    open Given build schema public

  module Recall where
    open InContext class (λ t → M.interpret (T t)) public
    definition : K.Tm Γ (K.Π (U i)
      (K.Π parameter (K.Π (Id top top) (parameter [ wk ] [ wk ]))))
    definition = lam (lam (lam (top ⟨ wk ⟩)))

    schema : Implements recall ident definition
    schema = bind (λ u _ → type-arg ident (T u)) λ u k →
      bind (λ x h → K.cast (rev (instantiates ident (T u))) (value u (snd k) x (snd h))) λ x h →
      bind (λ q e → argument _ u (instantiates ident (T u)) (snd k) x (snd h) q (snd e)) λ q e →
      end (Return.there _ (Return.here (instantiates ident (T u)) (value u (snd k) x (snd h))))
        (λ t eq → cong (λ a → M.interpret (T a)) (inj eq))

    open Given recall schema public

  module Pick where
    open InContext class (λ t → M.interpret (T t)) public
    definition : K.Tm Γ (K.Π (U i) (K.Π parameter (parameter [ wk ])))
    definition = lam (lam top)

    schema : Implements pick ident definition
    schema = bind (λ u _ → type-arg ident (T u)) λ u k →
      bind (λ x h → K.cast (rev (instantiates ident (T u))) (value u (snd k) x (snd h))) λ x h →
      end (Return.here (instantiates ident (T u)) (value u (snd k) x (snd h)))
        (λ t eq → cong (λ a → M.interpret (T a)) (inj eq))

    open Given pick schema public

  module Forward where
    -- The result is an Id type. Read its endpoint using only the
    -- classifiers of the two codes in the index. Values in Id are
    -- never compared. Invalid codes are unreachable via the schema.
    valid = λ u x → and? (choice codes (hit type) (class u)) (choice codes (hit u) (class x))
    module AtIndex (u x : Code) = Chosen {P = (hit type ≡ class u) × (hit u ≡ class x)}
      (λ p q → cong₂ _,_ (decided (choice codes) (fst p) (fst q))
        (decided (choice codes) (snd p) (snd q)))
      (λ { (k , h) → M.interpret (Id (value u k x h) (value u k x h)) })
      (M.interpret (T type))

    decode : Code → M.Env Γ → Set i
    decode (_ ∙ u ∙ x ∙ _) = AtIndex.get u x (valid u x)
    decode _ = M.interpret (T type)

    actual = λ u k x h → AtIndex.agrees u x (k , h) (valid u x)

    open InContext class decode public
    definition : K.Tm Γ (K.Π (U i)
      (K.Π parameter (K.Π (Id top top) (Id top top [ wk ]))))
    definition = lam (lam (lam top))

    schema : Implements forward ident definition
    schema = bind (λ u _ → type-arg ident (T u)) λ u k →
      bind (λ x h → K.cast (rev (instantiates ident (T u))) (value u (snd k) x (snd h))) λ x h →
      bind (λ q e → argument _ u (instantiates ident (T u)) (snd k) x (snd h) q (snd e)) λ q e →
      end (Return.here (domain-id _ u (instantiates ident (T u)) _)
        (proof u (snd k) x (snd h) q (snd e)))
        (λ t eq → trans (actual u (snd k) x (snd h)) (cong decode (inj eq)))

    open Given forward schema public
