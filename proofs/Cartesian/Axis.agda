{-# OPTIONS --safe --without-K #-}

-- The filling name can occur inside the probe index. A move only
-- needs to supply new readings at distinct coordinates. It may
-- forget information. The old reading is used on the diagonal.
module Cartesian.Axis where

open import Foundation
open import Cartesian.Uniform
open import Cartesian.Faces using (Dim; var; end; act-dim; _·_; act-assoc)
open import Cartesian.Container using (IsSet; pair-set)
open import Cartesian.Decision using (Decide; decided; module Test)
open import Cartesian.ProbeTypes using (Code; Value; Based; module Model)
open import Cartesian.ProbeFamily using (at-code)
open import Cartesian.Bundle using (module Sum)
open import Cartesian.Cocycle using (module Boundary)
open import Cartesian.ReindexBundle using (module ChangeBase)
open import Cartesian.Presentation using (Map; at; carries; tube; module Maps; module Retract)
open import PathRules using (Rules; module Derived)

private
  variable
    i : Level
    X Y : Set

module Display (R : Rules) {U} (eq : Decide U) where
  open Derived R using (funext)
  open Test eq using (coord?)
  open Model R eq using (Env; Query; at-probe; sub-probe; env-set; AnchoredAt; localizes; module Realize; module Reindex)

  Place : Set → Set
  Place X = Env X × Dim U

  read : ∀ {X} (w : World X) → Coord w → Query w → Place X
  read w t ρ = at-probe w ρ , act-dim ρ t

  shift : ∀ {w v : World X} (f : w ⇒ v) {t u} → act-dim (ren f) t ≡ u → ∀ (ρ : Query v) →
          act-dim (ρ · ren f) t ≡ act-dim ρ u
  shift f {t} p ρ = trans (sym (act-assoc ρ (ren f) t)) (cong (act-dim ρ) p)

  follow : ∀ {w v : World X} (f : w ⇒ v) {t u} → act-dim (ren f) t ≡ u → ∀ (ρ : Query v) →
           read w t (ρ · ren f) ≡ read v u ρ
  follow f {t} e ρ = cong₂ _,_ (sub-probe f ρ) (shift f {t} e ρ)

  fibre : (A : Code (Place X) i) → fst A → Line X i
  El (fibre A z) w t = ∀ ρ → snd A (read w t ρ) z
  res (fibre A z) f {t} e g ρ = subst (λ a → snd A a z) (follow f {t} e ρ) (g (ρ · ren f))

  object : Code (Place X) i → Line X i
  object A = Sum.total (fibre A)

  place-set : IsSet (Place X)
  place-set = pair-set env-set (λ _ → decided coord?)

  module Law {X i} (A : Code (Place X) i) where
    module Terms where
      row : fst A → Place X → Set i
      row z a = snd A a z
      merge : ∀ z {a b c} (p : a ≡ b) (q : b ≡ c) (r : a ≡ c) x →
              subst (row z) q (subst (row z) p x) ≡ subst (row z) r x
      merge z refl q r x = cong (λ e → subst (row z) e x) (place-set q r)

      adjust : ∀ w t z (g : ∀ ρ → row z (read w t ρ)) {ρ σ} → ρ ≡ σ → ∀ p →
               subst (row z) p (g ρ) ≡ g σ
      adjust w t z g {ρ} refl p = cong (λ e → subst (row z) e (g ρ)) (place-set p refl)

    open Terms
    individual : ∀ z → Laws (fibre A z)
    unit (individual z) w t g = funext λ ρ → adjust w t z g refl _
    comp (individual z) {w} f h {t} {u} e l g = funext λ ρ →
      let q = funext (λ a → sym (act-assoc ρ (ren h) (ren f a)))
          p = cong (read w t) q
          r = follow (chain f h) {t} (join-coord f h {t} e l) ρ
          x = g ((ρ · ren h) · ren f)
      in trans (merge z (follow f {t} e _) (follow h {u} l ρ) (trans p r) x)
        (trans (sym (merge z p r (trans p r) x)) (cong (subst (row z) r) (adjust w t z g q p)))

    laws : Laws (object A)
    laws = Sum.laws (fibre A) individual

  all-times : Code (Place X) i → Code (Env X) i
  all-times (Z , H) = Z , λ α z → ∀ t → H (α , t) z


  -- Restrict to a probe and keep ALL subsequent readings on
  -- that cube. This is a value of A over the probe, with tag z.
  post : Env U → Place X → Place X
  post β (α , t) = (β · α) , act-dim β t

  unit-place : ∀ a → post {X} var a ≡ a
  unit-place (α , s) = cong₂ _,_ (funext λ x → id-dim (α x)) (id-dim s)

  Entry : (A : Code (Place X) i) → fst A → Place X → Set i
  Entry A z a = ∀ β → snd A (post β a) z

  module Readings {X i} (A : Code (Place X) i) where
    open Law.Terms A
    extract : ∀ a z → Entry A z a → row z a
    extract a z h = subst (row z) (unit-place a) (h var)

    Cells : (w : World X) → Coord w → fst A → Set i
    Cells w t z = ∀ ρ → row z (read w t ρ)

    composite : ∀ w t ρ β → read {X} w t (β · ρ) ≡ post β (read w t ρ)
    composite w t ρ β = cong₂ _,_ (funext λ x → sym (act-assoc β ρ (env w x)))
                                   (sym (act-assoc β ρ t))

    observe : ∀ w t z → Cells w t z → ∀ ρ → Entry A z (read w t ρ)
    observe w t z g ρ β = subst (row z) (composite w t ρ β) (g (β · ρ))

    recover : ∀ w t z g ρ → extract _ z (observe w t z g ρ) ≡ g ρ
    recover w t z g ρ =
      let p = composite w t ρ var
          q = unit-place (read w t ρ)
      in trans (merge z p q (trans p q) _) (adjust w t z g (funext λ a → id-dim (ρ a)) _)

    transport-at : ∀ z {a b} (e : a ≡ b) h β →
      subst (Entry A z) e h β ≡ subst (row z) (cong (post β) e) (h β)
    transport-at z refl h β = refl

    two : ∀ w t z (g : Cells w t z) {ρ σ} → ρ ≡ σ → ∀ {a b c}
      (p : read w t ρ ≡ a) (q : a ≡ c) (l : read w t σ ≡ b) (m : b ≡ c) →
      subst (row z) q (subst (row z) p (g ρ)) ≡ subst (row z) m (subst (row z) l (g σ))
    two w t z g refl p q l m = trans (merge z p q (trans p q) _) (sym (merge z l m (trans p q) _))

    restricts : ∀ {w v : World X} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) z
        (g : Cells w t z) ρ →
      subst (Entry A z) (follow f {t} e ρ) (observe w t z g (ρ · ren f)) ≡
      observe v u z (snd (res (object A) f {t} e (z , g))) ρ
    restricts {w} {v} f {t} {u} e z g ρ = funext λ β →
      let p = follow f {t} e ρ
      in trans (transport-at z p (observe w t z g (ρ · ren f)) β)
        (two w t z g (funext λ x → act-assoc β ρ (ren f x)) (composite w t (ρ · ren f) β)
          (cong (post β) p) (follow f {t} e (β · ρ)) (composite v u ρ β))

  -- Only at distinct coordinates do we need a new reading.
  Move : Code (Place X) i → Set i
  Move A = ∀ α s t → ¬ (s ≡ t) → ∀ z → Entry A z (α , s) → snd A (α , t) z

  pointwise : (A : Code (Place X) i) →
    (∀ α s t → ¬ (s ≡ t) → ∀ z → snd A (α , s) z → snd A (α , t) z) → Move A
  pointwise A f α s t n z h = f α s t n z (Readings.extract A (α , s) z h)

  module With {X i} (A : Code (Place X) i) (go : Move A) where
    L = object A
    T = all-times A
    module Table = Realize T using (object; module AllRows; module Problem; module Fibre)
    open Readings A using (Cells; observe; recover; extract; restricts)
    private
      H = snd A

    extend-at : ∀ α s z → Entry A z (α , s) → snd T α z
    extend-at α s z g t with coord? s t
    ... | yes p = subst (λ r → H (α , r) z) p (extract (α , s) z g)
    ... | no n = go α s t n z g

    initial : ∀ α s z g → extend-at α s z g s ≡ extract (α , s) z g
    initial α s z g with coord? s s
    ... | no n = abort (n refl)
    ... | yes p = cong (λ e → subst (λ r → H (α , r) z) e (extract (α , s) z g)) (decided coord? p refl)

    save-at : ∀ z {α β s t} (p : α ≡ β) (q : s ≡ t) (g : Entry A z (α , s)) h →
      subst (Entry A z) (cong₂ _,_ p q) g ≡ h →
      subst (λ a → snd T a z) p (extend-at α s z g) ≡ extend-at β t z h
    save-at z refl refl g .g refl = refl

    select-at : ∀ z {α β s t} (p : α ≡ β) (q : s ≡ t) (x : snd T α z) →
      subst (λ a → H a z) (cong₂ _,_ p q) (x s) ≡ subst (λ a → snd T a z) p x t
    select-at z refl refl x = refl

    module AtTag (z : fst A) where
      module Row = Table.Fibre z using (line; whole)

      write : Map (fibre A z) Row.line
      at write w t g ρ = extend-at (at-probe w ρ) (act-dim ρ t) z (observe w t z g ρ)
      carries write {w} f {t} e g = funext λ ρ →
        save-at z (sub-probe f ρ) (shift f {t} e ρ) (observe w t z g (ρ · ren f)) _
                (restricts f {t} e z g ρ)

      read-at : Map Row.line (fibre A z)
      at read-at w t g ρ = g ρ (act-dim ρ t)
      carries read-at f {t} e g = funext λ ρ →
        select-at z (sub-probe f ρ) (shift f {t} e ρ) (g (ρ · ren f))

      recover-at : ∀ w t x → at read-at w t (at write w t x) ≡ x
      recover-at w t g = funext λ ρ →
        trans (initial (at-probe w ρ) (act-dim ρ t) z (observe w t z g ρ))
              (recover w t z g ρ)

      kan : Kan (fibre A z)
      kan = Retract.transfer write read-at recover-at Row.whole

    save : Map L Table.object
    at save w t (z , g) = z , at (AtTag.write z) w t g
    carries save f {t} e (z , g) = cong (z ,_) (carries (AtTag.write z) f {t} e g)

    select : Map Table.object L
    at select w t (z , g) = z , at (AtTag.read-at z) w t g
    carries select f {t} e (z , g) = cong (z ,_) (carries (AtTag.read-at z) f {t} e g)

    round : ∀ w t x → at select w t (at save w t x) ≡ x
    round w t (z , g) = cong (z ,_) (AtTag.recover-at z w t g)

    module Transfer = Retract save select round
    whole : AnchoredAt T → Kan L
    whole s = Transfer.transfer (Table.AllRows.whole s)

    module Problem {r φ} (b : Tube L r φ) where
      module P = Sum.Boundary (fibre A) b using (Common; solve; module Given)
      module Paths = Boundary R (fibre A) b using (Coherent; module Along)
      open P public using (Common)
      open Paths public using (Coherent)
      solve : Common → Filler b
      solve = P.solve AtTag.kan
      from-paths : Coherent → Filler b
      from-paths d = Paths.Along.whole d AtTag.kan

      necessary : Filler b → Common
      necessary = P.Given.necessary R (Law.individual A)

  rename : (X → Dim Y) → Place Y → Place X
  rename δ (α , t) = (α · δ) , t

  module Base {X Y i} (δ : X → Dim Y) (A : Code (Place X) i) where
    A′ = at-code (rename δ) A
    open Law.Terms A using (row; merge)
    module P = Readings A using (extract; observe; composite; transport-at; two)
    module Q = Readings A′ using (extract; observe; composite)

    align : ∀ w ρ → at-probe (pull δ w) ρ ≡ at-probe w ρ · δ
    align w ρ = funext λ x → act-assoc ρ (env w) (δ x)
    at-place : ∀ w t ρ → read (pull δ w) t ρ ≡ rename δ (read w t ρ)
    at-place w t ρ = cong₂ _,_ (align w ρ) refl

    change : ∀ z → Change (sub δ) (fibre A z) (fibre A′ z)
    apply (change z) w {t} refl g = λ ρ → subst (row z) (at-place w t ρ) (g ρ)

    commute : ∀ a β → rename δ (post β a) ≡ post β (rename δ a)
    commute (α , t) β = cong (_, act-dim β t) (funext λ x → sym (act-assoc β α (δ x)))

    rebase : ∀ z a → Entry A′ z a → Entry A z (rename δ a)
    rebase z a h β = subst (row z) (commute a β) (h β)

    private
      mapped : ∀ z {a b} (p : a ≡ b) x →
        subst (row z) (cong (rename δ) p) x ≡ subst (λ γ → snd A′ γ z) p x
      mapped z refl x = refl

    extracts : ∀ z a h → P.extract (rename δ a) z (rebase z a h) ≡ Q.extract a z h
    extracts z a h = trans (merge z (commute a var) (unit-place (rename δ a))
      (cong (rename δ) (unit-place a)) (h var)) (mapped z (unit-place a) (h var))

    private
      compose-at : ∀ z {a b c d} (p : a ≡ rename δ b) (q : b ≡ c) (r : rename δ c ≡ d) x →
        subst (row z) (trans (cong (rename δ) q) r) (subst (row z) p x) ≡
        subst (row z) r (subst (λ γ → snd A′ γ z) q (subst (row z) p x))
      compose-at z p refl r x = refl

    observed : ∀ w t z g ρ →
      subst (Entry A z) (at-place w t ρ) (P.observe (pull δ w) t z g ρ) ≡
      rebase z (read w t ρ) (Q.observe w t z (apply (change z) w {t} refl g) ρ)
    observed w t z g ρ = funext λ β →
      let p = at-place w t ρ
          q = at-place w t (β · ρ)
          h = Q.composite w t ρ β
          r = commute (read w t ρ) β
      in trans (P.transport-at z p (P.observe (pull δ w) t z g ρ) β)
        (trans (P.two (pull δ w) t z g refl (P.composite (pull δ w) t ρ β) (cong (post β) p)
          q (trans (cong (rename δ) h) r)) (compose-at z q h r (g (β · ρ))))

    square-at : ∀ z {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) x →
      res (fibre A′ z) f {t} e (apply (change z) w {t} refl x) ≡
      apply (change z) v {u} refl (res (fibre A z) (pull-map δ f) {t} e x)
    square-at z {w} {v} f {t} {u} e g = funext λ ρ →
      let p = at-place w t (ρ · ren f)
          q = follow f {t} e ρ
          d = follow (pull-map δ f) {t} e ρ
          r = at-place v u ρ
          x = g (ρ · ren f)
      in trans (sym (mapped z q (subst (row z) p x))) (trans
        (merge z p (cong (rename δ) q) (trans d r) x) (sym (merge z d r (trans d r) x)))

    module Bundle = ChangeBase R δ (fibre A) (fibre A′) change square-at using
      (conversion; square; module Tubes; module Pulling)
    open Bundle public using (conversion; square; module Tubes)

    pull-move : Move A → Move A′
    pull-move go α s t n z g = go (α · δ) s t n z (rebase z (α , s) g)

  module Across {X Y i} (δ : X → Dim Y) (A : Code (Place X) i) (go : Move A) where
    open Base δ A public using (A′; conversion; pull-move; module Tubes)
    open Base δ A using (rebase; extracts; observed; align; change; module Bundle; module P; module Q)
    module L = With A go using (T; save; select; extend-at; select-at; save-at; round; whole; module AtTag; module Problem)
    module N = With A′ (pull-move go) using (save; select; extend-at; round; whole; module AtTag)
    module U = Reindex δ L.T using (conversion; module Comparing; module Row)

    private
      extension : ∀ α s z g t →
        L.extend-at (α · δ) s z (rebase z (α , s) g) t ≡ N.extend-at α s z g t
      extension α s z g t with coord? s t
      ... | no n = refl
      ... | yes p = cong (subst (λ u → snd A′ (α , u) z) p) (extracts z (α , s) g)

    module AtTag (z : fst A) where
      module P₀ = L.AtTag z using (write; read-at; recover-at; kan; module Row)
      module Q₀ = N.AtTag z using (write; read-at; recover-at; kan; module Row)
      module Fibre = U.Row z using (conversion; uniform)
      write : ∀ w {t u} (e : t ≡ u) x →
        apply Fibre.conversion w e (at P₀.write (pull δ w) t x) ≡
        at Q₀.write w u (apply (change z) w e x)
      write w {t} refl g = funext λ ρ →
        let s = act-dim ρ t
            h = Q.observe w t z (apply (change z) w {t} refl g) ρ
        in trans (L.save-at z (align w ρ) (refl {x = s}) (P.observe (pull δ w) t z g ρ) _
                    (observed w t z g ρ)) (funext (extension (at-probe w ρ) s z h))

      read-at : ∀ w {t u} (e : t ≡ u) x →
        apply (change z) w e (at P₀.read-at (pull δ w) t x) ≡
        at Q₀.read-at w u (apply Fibre.conversion w e x)
      read-at w {t} refl g = funext λ ρ → L.select-at z (align w ρ)
        (refl {x = act-dim ρ t}) (g ρ)

      stable : Preserves (change z) P₀.kan Q₀.kan
      stable = Maps.Return.preserves P₀.write Q₀.write (change z) Fibre.conversion write
        P₀.read-at Q₀.read-at P₀.recover-at Q₀.recover-at read-at
        {P₀.Row.whole} {Q₀.Row.whole} Fibre.uniform

    -- Restrict the original tube and its projected path equations.
    -- Both sides then normalize their own generic cap.
    module Recompute {r φ} (b : Tube (object A) r φ) (d : L.Problem.Coherent b) =
      Bundle.Pulling.Stable.Recompute b L.AtTag.kan N.AtTag.kan AtTag.stable d

    save : ∀ w {t u} (e : t ≡ u) x →
      apply U.conversion w e (at L.save (pull δ w) t x) ≡
      at N.save w u (apply conversion w e x)
    save w e (z , g) = cong (z ,_) (AtTag.write z w e g)

    select : ∀ w {t u} (e : t ≡ u) x →
      apply conversion w e (at L.select (pull δ w) t x) ≡
      at N.select w u (apply U.conversion w e x)
    select w e (z , g) = cong (z ,_) (AtTag.read-at z w e g)

    module Square = Maps L.save N.save conversion U.conversion save using (match; module Return)
    module Read = Square.Return L.select N.select L.round N.round select using (preserves; module L; module N)

    module Comparing (s : AnchoredAt L.T) (n : AnchoredAt (all-times A′)) where
      stable = Read.preserves {U.Comparing.L.whole s n} {U.Comparing.N.whole s n}
        (U.Comparing.stable s n)
      private
        K = Read.L.transfer (U.Comparing.L.whole s n)
        H = Read.N.transfer (U.Comparing.N.whole s n)
      substitute = Tubes.substitute {K} {H} stable
      new-wall = Tubes.on-restricted-wall {K} {H} stable

    module Uniform s = Comparing s (localizes δ L.T s)
