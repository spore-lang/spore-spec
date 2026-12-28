{-# OPTIONS --safe --without-K #-}

-- Interpret syntax before and after specializing dimensions. A path
-- at 1 reduces to its right endpoint, but the corresponding change
-- of shared value uses the path itself, including for a loop.
module Cartesian.SideModel where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; act-dim; _·_)
open import Cartesian.Pointed using (Type; El; forget; pull)
open import Cartesian.PointedEquality using (module Lines)
open import Cartesian.PointedEquiv using (maps)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.PathSystem using (module Edge)
open import PathRules using (Rules; module Derived)

private
  variable
    J X Y V : Set
    i j k : Level

Cell : (T : Type J i) → J → Set i
Cell T α = Σ (fst T) (snd (forget T) α)

slice : (T : Type J i) → (α : J) → El T → Cell T α
slice T α x = fst x , snd x α

binary : (A : Type J i) (B : Type J j) (C : Type J k) → El (maps A (maps B C)) →
  ∀ α → Cell A α → Cell B α → Cell C α
binary A B C f α (x , a) (y , b) = fst f x y , snd f α x a y b

module With (S : Symbols) (J V : Set) (level : Symbols.Sort S → Level) where
  open Syntax S
  open Lines V using (Path)
  private
    variable
      A : Sort

  record Model : Setω where
    field
      obj : (A : Sort) → Type J (level A)
      val : Vertex A → El (obj A)
      path : (e : Edge A) → El (Path (obj A) (val (ends e false)) (val (ends e true)))
      op : (f : Op A) → El (maps (obj (dom f)) (maps (obj (arg f)) (obj A)))

  module Read (M : Rules) (D : Model) where
    open Model D public
    open Derived M using (funext)
    private
      module E {A : Sort} (e : Edge A) =
        Edge M V (obj A) (val (ends e false)) using (read; target)

    Local : (A : Sort) → J → Set (level A)
    Local A = Cell (obj A)
    combine : (f : Op A) → ∀ α → Local (dom f) α → Local (arg f) α → Local A α
    combine {A} f = binary (obj (dom f)) (obj (arg f)) (obj A) (op f)

    -- The residual term has already been normalized at this probe.
    render : ∀ α → Normal V A → Local A α
    render {A} α (atom a) = slice (obj A) α (val a)
    render α (neutral e v) = fst (val (ends e false)) , snd (path e) α v
    render α (node f a b) = combine f α (render α a) (render α b)

    origin : Normal X A → fst (obj A)
    origin (atom a) = fst (val a)
    origin (neutral e x) = fst (val (ends e false))
    origin (node f a b) = fst (op f) (origin a) (origin b)

    mark : (t : Normal X A) → ∀ α → (X → Dim V) → snd (forget (obj A)) α (origin t)
    mark (atom a) α _ = snd (val a) α
    mark (neutral e x) α σ = E.read e (val (ends e true)) (path e) α (σ x)
    mark (node f a b) α σ = snd (op f) α (origin a) (mark a α σ) (origin b) (mark b α σ)

    endpoint : (e : Edge A) → ∀ α d →
      (fst (val (ends e false)) , E.read e (val (ends e true)) (path e) α d) ≡
      render α (project e d)
    endpoint e α (end false) = refl
    endpoint {A} e α (end true) = cong (slice (obj A) α) (E.target e (val (ends e true)) (path e))
    endpoint e α (var _) = refl

    computes : (t : Normal X A) → ∀ α (σ : X → Dim V) →
      (origin t , mark t α σ) ≡ render α (sub σ t)
    computes (atom _) α σ = refl
    computes (neutral e x) α σ = endpoint e α (σ x)
    computes (node f a b) α σ = cong₂ (combine f α) (computes a α σ) (computes b α σ)

    -- P can enumerate all probes, or all coordinates at one
    -- probe. The latter keeps the shared origin of an entire line.
    module AtProbes {P : Set} (probe : P → J) where
      -- A section with its comparison to the specialized syntax,
      -- retaining the proof used at every probe.
      Realizes : (P → Normal V A) → Set (level A)
      Realizes {A} u = Σ (El (pull probe (obj A))) λ z → ∀ α → slice (pull probe (obj A)) α z ≡ render (probe α) (u α)

      realize : (σ : P → X → Dim V) (t : Normal X A) → Realizes (λ α → sub (σ α) t)
      realize σ t = (origin t , (λ α → mark t (probe α) (σ α))) , λ α → computes t (probe α) (σ α)

      realign : ∀ {u v : P → Normal V A} → (∀ α → u α ≡ v α) → Realizes u → Realizes v
      realign e (z , h) = z , λ α → trans (h α) (cong (render (probe α)) (e α))

      private
        pair : (f : Op A) {a : P → Normal V (dom f)} {b : P → Normal V (arg f)} →
          Realizes a → Realizes b → Realizes (λ α → node f (a α) (b α))
        pair f ((x , h) , p) ((y , k) , q) =
          (fst (op f) x y , (λ α → snd (op f) (probe α) x (h α) y (k α))) ,
          λ α → cong₂ (combine f (probe α)) (p α) (q α)

        compose-pair : (f : Op A) {a a′ : P → Normal V (dom f)} {b b′ : P → Normal V (arg f)}
          (p : ∀ α → a α ≡ a′ α) (q : ∀ α → b α ≡ b′ α) (x : Realizes a) (y : Realizes b) →
          realign (λ α → cong₂ (node f) (p α) (q α)) (pair f x y) ≡
          pair f (realign p x) (realign q y)
        compose-pair f p q (x , h) (y , k) = cong (_ ,_) (funext λ α → step α (h α) (k α) (p α) (q α))
          where
            step : ∀ α {u v a a′ b b′} (e : u ≡ render (probe α) a) (d : v ≡ render (probe α) b)
              (l : a ≡ a′) (r : b ≡ b′) →
              trans (cong₂ (combine f (probe α)) e d) (cong (render (probe α)) (cong₂ (node f) l r)) ≡
              cong₂ (combine f (probe α)) (trans e (cong (render (probe α)) l)) (trans d (cong (render (probe α)) r))
            step _ refl refl refl refl = refl

        -- Abstract over the endpoint and the actual path to it. This
        -- also equates the endpoint identifications used by a cap.
        arrives : (T : Type J i) (a b : El T) (e : El (Path T a b)) →
          let module G = Edge M V T a in
          _≡_ {A = Σ (El (pull probe T)) λ x → ∀ α → slice (pull probe T) α x ≡ slice T (probe α) b}
            ((fst b , (λ α → snd b (probe α))) , (λ _ → refl))
            ((fst a , (λ α → G.read b e (probe α) (end true))) , λ α → cong (slice T (probe α)) (G.target b e))
        arrives T (x , h) (.x , k) (refl , u) = refl

      natural : (σ : P → Y → Dim V) (δ : X → Dim Y) (t : Normal X A) →
        realign (λ α → comp (σ α) δ t) (realize σ (sub δ t)) ≡ realize (λ α → σ α · δ) t
      natural σ δ (atom _) = refl
      natural σ δ (neutral e x) with δ x
      ... | end false = refl
      ... | end true = arrives _ (val (ends e false)) (val (ends e true)) (path e)
      ... | var y = cong (_ ,_) (funext λ α → right (endpoint e (probe α) (σ α y)))
        where
          right : ∀ {i} {T : Set i} {x y : T} (p : x ≡ y) → trans p refl ≡ p
          right refl = refl
      natural σ δ (node f a b) = trans
        (compose-pair f (λ α → comp (σ α) δ a) (λ α → comp (σ α) δ b)
          (realize σ (sub δ a)) (realize σ (sub δ b)))
        (cong₂ (pair f) (natural σ δ a) (natural σ δ b))

    open AtProbes id public
