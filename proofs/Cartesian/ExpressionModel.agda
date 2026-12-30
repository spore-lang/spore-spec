{-# OPTIONS --safe --without-K --two-level #-}

-- A logical assignment supplies the actual local values and proofs.
-- Interpret small Id types using the same endpoints even when a
-- generic function takes a proof as an ordinary element.
module Cartesian.ExpressionModel where

open import Cartesian.Expression
open import Cartesian.ExpressionKernel using (Frame)
open import Cartesian.CallLocals using (module Caller)
import Syntax as K

Data : (Code → Set) → Code → Set
Data X (ref 3 ∙ a) = List (Data X a)
Data X t = X t

private
  -- Only evidence of success of a discrete test is erased. The
  -- inhabitant stored in a proof slot is always a relevant field.
  absurd : ∀ {i} {A : Set i} → .(h : ⊥) → A
  absurd ()

  choose : ∀ {A : Set} → Dec A → .(h : A) → A
  choose (yes x) _ = x
  choose (no bad) h = absurd (bad h)

  not-sort : ∀ Γ u → hit type ≡ types Γ u → u ≡ type → ⊥
  not-sort Γ .type () refl

  not-id : ∀ Γ u x y → hit type ≡ infer Γ (id-type ∙ u ∙ x ∙ y) → ⊥
  not-id _ _ _ _ ()

module Open (Γ : List Code) (ok : Context.Typed [] Γ) (X : Code → Set) where
  open Caller Γ using (Assignment; module Assignment)
  open Assignment
  open Small Γ
  Env = Assignment (Data X)
  ν = types Γ

  private
    -- A stored value has the type of its declaration. Context
    -- weakening recovers this fact even for a late occurrence.
    stored : ∀ u x → ValidType u → hit u ≡ infer Γ x → Context.Form Γ u
    stored u x h e with origin Γ x | e
    ... | bound-at i | p = Context.classifier-at Γ ok i p
    ... | small | p = abort (not-sort Γ u h (inj p))
    ... | unknown | ()

    at-slot : ∀ u x → ValidType u → hit u ≡ infer Γ x →
      (∀ a l r → u ≡ id-type ∙ a ∙ l ∙ r → ⊥) → Slot Γ u x
    at-slot u x h e n with stored u x h e
    ... | inl p = abort (not-sort Γ u h p)
    ... | inr (inl p) = p , e
    ... | inr (inr (eq , _)) = abort (n _ _ _ eq)

    stored-id : ∀ u x y q → About Γ u x y q → Slot Γ u x × Slot Γ u y
    stored-id u x y q e with origin Γ q | e
    ... | small | ()
    ... | unknown | ()
    ... | bound-at i | p with Context.classifier-at Γ ok i p
    ...   | inl ()
    ...   | inr (inl ())
    ...   | inr (inr (_ , h , k)) = h , k

    bound-value : ∀ u x → .(h : Slot Γ u x) → Env → Data X u
    bound-value u x h a = local-value a u x (choose (slot? Γ u x) h)

    -- At a caller slot, agree with the original assignment. New
    -- compound types may additionally depend on this assignment.
    record Field (u : Code) : Set₁ where
      constructor field-of
      field
        F : Env → Set
        get : ∀ x → .(e : hit u ≡ ν x) → (a : Env) → F a
        base : .(h : hit type ≡ infer Γ u) → ∀ a → Data X u ≡ F a
        slot : ∀ i → .(h : Slot Γ u (local i)) → ∀ a →
          cast (base (fst h) a) (bound-value u (local i) h a) ≡ get (local i) (snd h) a
    open Field

    variable-at : ∀ u x → Slot Γ u x → Σ ℕ λ i → x ≡ local i
    variable-at u x h with origin Γ x | snd h
    ... | bound-at i | _ = i , refl
    ... | small | p = abort (bad u (fst h) (inj p))
      where
        bad : ∀ t → hit type ≡ infer Γ t → t ≡ type → ⊥
        bad .type () refl
    ... | unknown | ()

    variable-value : ∀ {u} (r : Field u) x (h : Slot Γ u x) .(e : hit u ≡ ν x) a →
      cast (base r (fst h) a) (bound-value u x h a) ≡ get r x e a
    variable-value {u} r x h e a with variable-at u x h
    ... | i , refl = slot r i h a

    atomic : ∀ i → .(h : ValidType (ref i)) → Field (ref i)
    atomic i h = field-of (λ _ → X (ref i)) (λ x → read x (head Γ x)) (λ _ _ → refl) (λ _ _ _ → refl)
      where
        read : ∀ x {t} → Head Γ x t → .(e : hit (ref i) ≡ t) → Env → X (ref i)
        read x plain e = bound-value (ref i) x (at-slot (ref i) x h e (λ _ _ _ ()))
        read _ invalid-at ()
        read _ (small-at d _) e = absurd (not-sort Γ (ref i) h (d e))
        read _ (list-value u t _) e = absurd (bad u (fst (classifier-of (list ∙ u) t e)))
          where
            bad : ∀ u → ref i ≡ list ∙ u → ⊥
            bad _ ()
        read _ (refl-at u x t) e = absurd (bad u x (fst (classifier-of (id-type ∙ u ∙ x ∙ x) t e)))
          where
            bad : ∀ u x → ref i ≡ id-type ∙ u ∙ x ∙ x → ⊥
            bad _ _ ()

    sequence : ∀ u → Field u → .(h : ValidType (list ∙ u)) → Field (list ∙ u)
    sequence u r h = field-of (λ a → List (F r a)) (λ x → read x (head Γ x) refl) lift (λ _ _ _ → refl)
      where
        smaller : hit type ≡ infer Γ (list ∙ u) → hit type ≡ infer Γ u
        smaller p with infer Γ u | p
        ... | hit (ref 0) | _ = refl
        ... | hit (ref (suc _)) | ()
        ... | hit (_ ∙ _) | ()
        ... | miss | ()

        lift : .(p : hit type ≡ infer Γ (list ∙ u)) → ∀ a → List (Data X u) ≡ List (F r a)
        lift p a = cong List (base r (smaller p) a)

        read : ∀ x {t} → Head Γ x t → .(t ≡ ν x) →
          .(e : hit (list ∙ u) ≡ t) → (a : Env) → List (F r a)
        read x plain _ e a =
          cast (lift (fst (at-slot (list ∙ u) x h e (λ _ _ _ ()))) a)
            (bound-value (list ∙ u) x (at-slot (list ∙ u) x h e (λ _ _ _ ())) a)
        read _ (list-value _ _ no-items) _ _ _ = []
        read _ (list-value v _ (more-items x xs)) p e a =
          get r x (snd (fst (elements u v x xs (trans e p)))) a ∷
          read xs (head Γ xs) refl (snd (snd (elements u v x xs (trans e p)))) a
        read _ invalid-at _ ()
        read _ (small-at d _) _ e = absurd (not-sort Γ (list ∙ u) h (d e))
        read _ (refl-at v x t) _ e = absurd (bad v x (fst (classifier-of (id-type ∙ v ∙ x ∙ x) t e)))
          where
            bad : ∀ v x → list ∙ u ≡ id-type ∙ v ∙ x ∙ x → ⊥
            bad _ _ ()

    -- Transport an actual caller proof along the interpretation of
    -- its carrier. At base types this computes to that proof itself.
    lift-path : ∀ {A B : Set} (p : A ≡ B) {x y : A} → x ≡ y → cast p x ≡ cast p y
    lift-path refl q = q

    align : ∀ {A : Set} {x y x′ y′ : A} → x ≡ x′ → y ≡ y′ → x ≡ y → x′ ≡ y′
    align refl refl p = p

    same : ∀ {u} (r : Field u) x y → .(p : ValidType (id-type ∙ u ∙ x ∙ y)) → x ≡ y → ∀ a →
      get r x (snd (fst (endpoints u x y p))) a ≡ get r y (snd (snd (endpoints u x y p))) a
    same r x .x _ refl _ = refl

    equality : ∀ u → Field u → ∀ x y → .(h : ValidType (id-type ∙ u ∙ x ∙ y)) →
      Field (id-type ∙ u ∙ x ∙ y)
    equality u r x y h = field-of family (λ q → read q (head Γ q))
      (λ p → absurd (not-id Γ u x y p)) (λ i p → absurd (not-id Γ u x y (fst p)))
      where
        family : Env → Set
        family a = get r x (snd (fst (endpoints u x y h))) a ≡ get r y (snd (snd (endpoints u x y h))) a

        earlier : ∀ q → About Γ u x y q → ∀ a → family a
        earlier q e a =
          let p , s = stored-id u x y q e
              l = choose (slot? Γ u x) p
              k = choose (slot? Γ u y) s
              v = local-proof a u x y l k q e
              left = variable-value r x p (snd (fst (endpoints u x y h))) a
              right = variable-value r y s (snd (snd (endpoints u x y h))) a
          in align left right (lift-path (base r (fst p) a) v)

        read : ∀ q {t} → Head Γ q t → .(e : hit (id-type ∙ u ∙ x ∙ y) ≡ t) → ∀ a → family a
        read q plain e = earlier q (choose (choice codes _ (infer Γ q)) e)
        read _ invalid-at ()
        read _ (small-at d _) e = absurd (not-sort Γ _ h (d e))
        read _ (list-value v t _) e = absurd (bad v (fst (classifier-of (list ∙ v) t e)))
          where
            bad : ∀ v → id-type ∙ u ∙ x ∙ y ≡ list ∙ v → ⊥
            bad _ ()
        read _ (refl-at v z t) e =
          same r x y h (choose (codes x y) (diagonal (fst (classifier-of (id-type ∙ v ∙ z ∙ z) t e))))
          where
            diagonal : id-type ∙ u ∙ x ∙ y ≡ id-type ∙ v ∙ z ∙ z → x ≡ y
            diagonal eq = trans (cong (fst ∘ (snd ∘ parts)) eq) (sym (cong (snd ∘ (snd ∘ parts)) eq))

    interpret : ∀ {u} → Structure u → .(h : ValidType u) → Field u
    interpret (basic i) h = atomic i h
    interpret (list-shape {u} s) h = sequence u (interpret s (element-type u h)) h
    interpret (id-shape {u} s x y) h = equality u (interpret s (fst (fst (endpoints u x y h)))) x y h

    field-for : ∀ u → .(h : ValidType u) → Field u
    field-for u h = interpret (structure (head Γ u) h) h

  Δ = K._▻_ K.ε (K.payload Env)
  input : K.Tm Δ (K.payload Env)
  input = K.cast (K.sub-payload K.wk) K.top

  val : ∀ u x → .(h : IsValue ν u x) → (a : Env) → F (field-for u (fst h)) a
  val u x h = get (field-for u (fst h)) x (snd h)

  frame : Frame Γ Δ
  Frame.T frame u h = K.field-type (F (field-for u h)) input
  Frame.read frame u x h = K.field-value (val u x h) input
  Frame.lists frame u h = K.field-list (F (field-for u h)) input
  Frame.empty-list frame u h = K.field-nil (F (field-for u h)) input
  Frame.list-item frame u x xs h k =
    K.field-item (F (field-for u (fst h))) (val u x h) (val (list ∙ u) xs k) input
  Frame.ids frame u x y h k = K.field-id (val u x h) (val u y k) input
  Frame.identity frame u x h =
    K.then-eq (K.field-refl (val u x h) input)
      (K.same-index codes {x} {x}
        (λ p → K.field-value (same (field-for u (fst h)) x x (id-type-of u x x h h) p) input)
        refl (choose (codes x x) refl))
