{-# OPTIONS --safe --without-K --two-level #-}

-- Lift a local checking rule to an expected type that can reduce on
-- faces. Only the syntactic vertices have decidable equality. The
-- dimension context and the types denoted by the vertices need not.
open import Foundation
open import Cartesian.Decision using (Decide; decided; module Verdict)

module Cartesian.FibreCheck {B P : Set} (db : Decide B) (dp : Decide P)
    (endpoint : P → Bool → B) where

open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.Faces using (Face; Holds; Dim; var; bound; _+ᵈ_; _·_; act; act-assoc; restrict-out; merge)
import Cartesian.Cover as DNF
import Cartesian.Clauses as Clauses

private
  variable
    X Y V W : Set

symbols : Symbols
Symbols.Sort symbols = ⊤
Symbols.Vertex symbols _ = B
Symbols.Edge symbols _ = P
Symbols.Op symbols _ = ⊥
Symbols.ends symbols = endpoint
Symbols.dom symbols ()
Symbols.arg symbols ()
Symbols.vertex? symbols = db
Symbols.edge? symbols = dp
Symbols.op? symbols ()

open Syntax symbols public using (Normal; atom; neutral; sub; project; comp; resp)
Expected : Set → Set
Expected X = Normal X tt

module Local {A : Set} (embed : A → B)
    (one : ∀ {a b} → embed a ≡ embed b → a ≡ b)
    (recognize : (t : B) → Dec (Σ A λ a → embed a ≡ t))
    (Allows : A → Set)
    (allowed : ∀ a (h k : Allows a) → h ≡ k)
    (allows? : ∀ a → Dec (Allows a)) where
  Checks : Expected X → Set
  Checks n = Σ A λ a → Allows a × (atom (embed a) ≡ n)

  private
    Match : B → Expected X → Set
    Match a (atom b) = a ≡ b
    Match a (neutral _ _) = ⊥

    encode : ∀ {a} {n : Expected X} → atom a ≡ n → Match a n
    encode refl = refl

    decode : ∀ {a} (n : Expected X) → Match a n → atom a ≡ n
    decode (atom _) p = cong atom p
    decode (neutral _ _) ()

    back : ∀ {a} {n : Expected X} (p : atom a ≡ n) → decode {a = a} n (encode p) ≡ p
    back refl = refl

    paths : ∀ {a} {n : Expected X} (p q : atom a ≡ n) → p ≡ q
    paths {a = a} refl q = trans (cong (decode {a = a} (atom a))
      (decided db refl (encode q))) (back q)

  inject : ∀ {a b : A} → atom {X} {tt} (embed a) ≡ atom (embed b) → a ≡ b
  inject p = one (encode p)

  private
    pair : ∀ {D : A → Set} (d d′ : Σ A D) → fst d ≡ fst d′ →
      (∀ a (p q : D a) → p ≡ q) → d ≡ d′
    pair (a , p) (.a , q) refl un = cong (a ,_) (un a p q)

  coherent : ∀ {n : Expected X} (d d′ : Checks n) → d ≡ d′
  coherent d d′ = pair d d′ (inject (trans (snd (snd d)) (sym (snd (snd d′)))))
    λ a → λ { (h , p) (k , q) → cong₂ _,_ (allowed a h k) (paths p q) }

  check : (n : Expected X) → Dec (Checks n)
  check (neutral _ _) = no λ { (_ , _ , ()) }
  check (atom b) with recognize b
  ... | no bad = no λ { (a , _ , p) → bad (a , encode p) }
  ... | yes (a , eq) with allows? a
  ...   | yes h = yes (a , h , cong atom eq)
  ...   | no bad = no λ { (_ , h , p) → bad (subst Allows (one (trans (encode p) (sym eq))) h) }

  -- The actual checker returns the entire derivation, including
  -- when the latter was obtained by specialization.
  computes : ∀ (n : Expected X) (d : Checks n) → check n ≡ yes d
  computes n d with check n
  ... | yes d′ = cong yes (coherent d′ d)
  ... | no bad = abort (bad d)

  restrict : ∀ {n : Expected X} (σ : X → Dim Y) → Checks n → Checks (sub σ n)
  restrict σ (a , h , p) = a , h , cong (sub σ) p

  convert : ∀ {n m : Expected X} → n ≡ m → Checks n → Checks m
  convert p (a , h , q) = a , h , trans q p

  module Cases (Scoped : {X : Set} → Expected X → Set)
      (synth : ∀ {X} (n : Expected X) → Dec (Scoped n)) where
    module Check {I Δ} (di : Decide I) (n : Expected (I +ᵈ Δ)) where
      open DNF I di using (Clause; Cover; post)
      open Clauses di using (clauses; live; recover; formula; parse; expand; module Specialize)
      open Specialize Δ using (fixes) renaming (restrict to assign)
      Xs = I +ᵈ Δ

      AtClause : Clause → Set
      AtClause c = Checks (sub (assign c) n)

      Each : Cover → Set
      Each [] = ⊤
      Each (c ∷ cs) = AtClause c × Each cs

      coherent-rows : ∀ cs (ds es : Each cs) → ds ≡ es
      coherent-rows [] _ _ = refl
      coherent-rows (c ∷ cs) (d , ds) (f , fs) = cong₂ _,_ (coherent d f) (coherent-rows cs ds fs)

      Bad : Cover → Set
      Bad cs = Σ Clause λ c → At c cs × (¬ AtClause c)

      private
        check-all : (cs : Cover) → Each cs ⊎ Bad cs
        check-all [] = inl tt
        check-all (c ∷ cs) with check (sub (assign c) n)
        ... | no fail = inr (c , here , fail)
        ... | yes d with check-all cs
        ...   | inl rest = inl (d , rest)
        ...   | inr (k , i , fail) = inr (k , there i , fail)

        get : ∀ {c cs} → Each cs → At c cs → AtClause c
        get ds here = fst ds
        get ds (there i) = get (snd ds) i

      -- A false guard has a scope check of its own, but emits no row.
      Accepted : Cover → Set
      Accepted cs = Each cs × (cs ≡ [] → Scoped n)
      Failure : Cover → Set
      Failure cs = Bad cs ⊎ ((cs ≡ []) × (¬ Scoped n))

      decide : (cs : Cover) → Accepted cs ⊎ Failure cs
      decide [] with synth n
      ... | yes h = inl (tt , λ _ → h)
      ... | no fail = inr (inr (refl , fail))
      decide cs@(_ ∷ _) with check-all cs
      ... | inl ds = inl (ds , λ ())
      ... | inr fail = inr (inl fail)

      rejects : ∀ {cs} → Failure cs → ¬ Accepted cs
      rejects (inl (_ , k , fail)) (ds , _) = fail (get ds k)
      rejects (inr (p , fail)) (_ , dead) = fail (dead p)

      module Run (φ : Face I) where
        cs = clauses φ
        open Verdict (Accepted cs) (Failure cs) (rejects {cs}) public
        result : Result
        result = decide cs

      -- At any later assignment every selected row still types the
      -- *original* RHS. It need not be the first row to become active.
      choose : ∀ cs → Each cs → (α : Xs → Dim V) → Holds (formula cs) (α ∘ bound) →
        Checks (sub α n)
      choose [] ds α ()
      choose (c ∷ cs) (d , _) α (inl u) = convert
        (trans (comp α (assign c) n) (resp (fixes c α (parse c u)) n)) (restrict α d)
      choose (c ∷ cs) (_ , ds) α (inr v) = choose cs ds α v

      Every : Face I → Set₁
      Every φ = ∀ {V} (α : Xs → Dim V) → Holds φ (α ∘ bound) → Checks (sub α n)

      sound : ∀ φ → Each (clauses φ) → Every φ
      sound φ ds α h = choose (clauses φ) ds α (expand φ h)

      -- Completeness tests an open point, not the two vertices of
      -- every free coordinate. No finiteness assumption on names.
      complete : ∀ φ → Every φ → Each (clauses φ)
      complete φ everywhere = collect (clauses φ) id
        where
          collect : ∀ cs → (∀ {c} → At c cs → At c (clauses φ)) → Each cs
          collect [] inc = tt
          collect (c ∷ cs) inc = everywhere (assign c)
            (post φ (var ∘ bound) (recover φ (c , inc here , live φ (inc here)))) ,
            collect cs (λ i → inc (there i))

      module Given (φ : Face I) (ds : Each (clauses φ)) where
        derive : Every φ
        derive = sound φ ds

        -- Compare arbitrary, independently chosen proofs of the guard.
        -- A later substitution may change which clause is selected.
        stable : ∀ (α : Xs → Dim V) (β : V → Dim W) h k →
          convert (comp β α n) (restrict β (derive α h)) ≡ derive (β · α) k
        stable α β h k = coherent _ _

        consistent : ∀ (α : Xs → Dim V) (β : V → Dim W) h k →
          fst (derive α h) ≡ fst (derive (β · α) k)
        consistent α β h k = cong fst (stable α β h k)

        rerun : ∀ (α : Xs → Dim V) (β : V → Dim W) h →
          check (sub (β · α) n) ≡ yes (convert (comp β α n) (restrict β (derive α h)))
        rerun α β h = computes _ _

    -- Restrict formal dimensions by endpoints, identification or renaming.
    -- Ambient inputs may use any of the newly available coordinates.
    module Change {I Δ J Γ} (di : Decide I) (dj : Decide J)
        (n : Expected (I +ᵈ Δ)) (φ : Face I)
        (δ : I → Dim J) (ρ : Δ → Dim (J +ᵈ Γ)) where
      θ = merge ((var ∘ bound) · δ) ρ
      ψ = act δ φ
      module Before = Check di n
      module After = Check dj (sub θ n)
      module Old = Clauses di
      module New = Clauses dj

      original : ∀ (α : J +ᵈ Γ → Dim V) → Holds ψ (α ∘ bound) →
        Holds φ ((α · θ) ∘ bound)
      original α h = DNF.pointwise I di φ (λ x → sym (act-assoc α (var ∘ bound) (δ x)))
        (restrict-out φ δ (α ∘ bound) h)

      module From (ds : Before.Each (Old.clauses φ)) where
        before = Before.sound φ ds

        -- Regenerate every live derivation from the original source.
        -- Neither an ordering of the covers nor an inverse of δ is needed.
        after : After.Every ψ
        after α h = convert (sym (comp α θ n)) (before (α · θ) (original α h))

        rows : After.Each (New.clauses ψ)
        rows = After.complete ψ after

        -- Independently running the finite checker can neither reject a
        -- live clause nor choose a different argument on an intersection.
        agrees : (fresh : After.Each (New.clauses ψ)) →
          ∀ (α : J +ᵈ Γ → Dim V) h k →
          convert (comp α θ n) (After.sound ψ fresh α h) ≡ before (α · θ) k
        agrees fresh α h k = coherent _ _

        -- The sole remaining condition for a fresh run is synthesis
        -- in the ambient context if the new cover becomes empty.
        module Fresh = After.Run ψ
        Rest = New.clauses ψ ≡ [] → Scoped (sub θ n)
        sufficient : Rest → Fresh.Pass Fresh.result
        sufficient dead = Fresh.passes Fresh.result (rows , dead)
        necessary : Fresh.Pass Fresh.result → Rest
        necessary ok = snd (Fresh.accept Fresh.result ok)

        rechecked : (ok : Fresh.Pass Fresh.result) → fst (Fresh.accept Fresh.result ok) ≡ rows
        rechecked ok = After.coherent-rows Fresh.cs _ _
