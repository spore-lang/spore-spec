{-# OPTIONS --safe --without-K #-}

-- Dependent runtime functions over a moving argument. The only
-- filling inputs are the transport of a variable and the filling
-- of the pure payload in the context of that variable.
module Cartesian.Exponential where

open import Foundation
open import Cartesian.Faces using (act-dim; Dim; var)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Container using (IsSet; discrete; pair-set)
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Guarded using (cut; module Model)
open import Cartesian.RuntimeArrow using (module Runtime; module Substitute)
open import Cartesian.Dependent using (Family; Fib; Boundary; Arrow)
open import Cartesian.Kripke using (Product; Operation; module Assemble; module Maps; AtDim; _∙_;
                                   arrow; hit; at-dim; run; op)
open import Cartesian.Context
open import Cartesian.Branch
open import PathRules using (Rules)
open import Task.Tree using (Signature; Command)
open Box

module Guard (R : Rules) (S : Signature) (commands : IsSet (Command S))
             {X i j} {A : Line X i} (law : Laws A) (D : Transport A)
             (B : Family A j) where
  open Model R S commands using (node; done; delay; request)
  module T = Runtime R S commands B
  open T using (Trace; observe; truncate; stage; branch; drop; computation)
  open Over D
  open Compare D D stay

  unchanged : Action B B
  unchanged a refl x = x

  module Lift (K : Filling B) (stable : Preserved unchanged K K) where
    module L (n : ℕ) = Cartesian.Branch.Layer R node law D (branch n)
    layer : ∀ n s → Filling (branch n s)
    finite : ∀ n → Filling (stage n)
    answer (finite zero) _ _ _ _ = cut
    at-base (finite zero) _ _ _ = refl
    at-side (finite zero) _ _ _ _ _ = refl
    moves (finite zero) _ _ _ _ _ = refl
    finite (suc n) = L.Build.fill-node n (layer n)
    layer n done = K
    layer n delay = finite n
    layer n (request _) = finite n

    down : ∀ n → Action (stage (suc n)) (stage n)
    down n a refl = drop n

    out : ∀ n s → Action (branch (suc n) s) (branch n s)
    out n done = unchanged
    out n delay = down n
    out n (request _) = down n

    module Forget (n : ℕ) = ChangeLayer R node law law D D stay
      {F = branch (suc n)} {G = branch n} (out n)

    coherent : ∀ n → Preserved (down n) (finite (suc n)) (finite n)
    coherent zero m a h refl = refl
    coherent (suc n) {b = b} {c} m a h refl =
      trans (sym (compare a _)) (F.preserves {K = layer (suc n)} {L = layer n} fields matched a h refl)
      where
        module F = Forget n
        fields : ∀ s → Preserved (out n s) (layer (suc n) s) (layer n s)
        fields done = stable
        fields delay = coherent n
        fields (request _) = coherent n

        compare : ∀ a {t} (x : Val (stage (suc (suc n))) a t) →
                  F.action a refl x ≡ drop (suc n) x
        compare a (done , k) = refl
        compare a (delay , k) = refl
        compare a (request _ , k) = refl

        matched : Match F.action b c
        include matched = include m
        bottom matched v l = trans (compare v _) (bottom m v l)
        side matched v l refl p q = trans (compare v _) (side m v l refl p q)

    module Diagram {J r φ} (b : Data computation J r φ) where
      at-depth : ∀ n → Data (stage n) J r φ
      cap (at-point (at-depth n) a h) = observe (cap (at-point b a h)) n
      wall (at-point (at-depth n) a h) t p = observe (wall (at-point b a h) t p) n
      attach (at-point (at-depth n) a h) p = cong (λ z → observe z n) (attach (at-point b a h) p)
      agree (at-point (at-depth n) a h) t p q = cong (λ z → observe z n) (agree (at-point b a h) t p q)
      cap-res (at-depth n) f h k = cong (λ z → observe z n) (cap-res b f h k)
      side-res (at-depth n) f h k e p q = cong (λ z → observe z n) (side-res b f h k e p q)

      match : ∀ n → Match (down n) (at-depth (suc n)) (at-depth n)
      include (match n) a h = h
      bottom (match n) a h = truncate (cap (at-point b a h)) n
      side (match n) a h {t} refl p q =
        trans (truncate (wall (at-point b a h) t p) n) (agree (at-point (at-depth n) a h) t p q)

    full : Filling computation
    observe (answer full b a h t) n = answer (finite n) (Diagram.at-depth b n) a h t
    truncate (answer full b a h t) n = coherent n (Diagram.match b n) a h refl
    at-base full b a h = T.Equality.ext λ n → at-base (finite n) (Diagram.at-depth b n) a h
    at-side full b a h t p = T.Equality.ext λ n → at-side (finite n) (Diagram.at-depth b n) a h t p
    moves full b f h k e = T.Equality.ext λ n → moves (finite n) (Diagram.at-depth b n) f h k e

    solve : ∀ {r φ} (b : Boundary computation r φ) → Cartesian.Kripke.Solution b
    solve = Solve.solution full

    module Pi {k} (P : Product computation k) = Assemble P solve

  -- When observations are sets externally, so are complete traces.
  -- This discharges the uniqueness required by the concrete product.
  module Cubes (small : ∀ w t x → IsSet (Fib B w t x)) where
    open Functions R
    private
      pi : ∀ {u v} {U : Set u} {V : U → Set v} →
           (∀ x → IsSet (V x)) → IsSet ((x : U) → V x)
      pi s {a = f} p q = Paths.unique f p q (λ x → s x _ _)

      proposition : ∀ {u} {U : Set u} → ((x y : U) → x ≡ y) → IsSet U
      proposition h {a} refl q = trans (sym (norm refl)) (norm q)
        where
          norm : ∀ {b} (p : a ≡ b) → trans (sym (h a a)) (h a b) ≡ p
          norm refl = cancel (h a a)
            where
              cancel : ∀ {u} {U : Set u} {x y : U} (r : x ≡ y) → trans (sym r) r ≡ refl
              cancel refl = refl

      views : ∀ n w t x → IsSet (T.View n w t x)
      views zero w t x = proposition (λ _ _ → refl)
      views (suc n) w t x = pair-set (discrete node) λ s → pi λ _ → at-head s
        where
          at-head : ∀ s → IsSet (Fib (branch n s) w t x)
          at-head done = small w t x
          at-head delay = views n w t x
          at-head (request _) = views n w t x

    traces : ∀ w t x → IsSet (Trace w t x)
    traces w t x {a} refl q = trans (sym (round refl)) (trans
      (cong (cong unpack) (packed refl (cong pack q))) (round q))
      where
        Seq = (n : ℕ) → T.View n w t x
        Edge : Seq → Set j
        Edge y = ∀ n → drop n (y (suc n)) ≡ y n
        packed : IsSet (Σ Seq Edge)
        packed = pair-set (pi λ n → views n w t x) (λ y → pi λ n → proposition (views n w t x))
        pack : Trace w t x → Σ Seq Edge
        pack z = observe z , truncate z
        unpack : Σ Seq Edge → Trace w t x
        observe (unpack z) = fst z
        truncate (unpack z) = snd z
        round : ∀ {b} (p : a ≡ b) → cong unpack (cong pack p) ≡ p
        round refl = refl

    module M = Maps R computation
    module Concrete = M.Represent (M.sets traces)

    functions = M.functions
    laws : Laws functions
    laws = Concrete.structure

    kan : (K : Filling B) → Preserved unchanged K K → Kan functions
    kan K stable = Lift.Pi.kan K stable Concrete.represent

module Substitution (R : Rules) (S : Signature) (commands : IsSet (Command S))
                    {X Y i j} {A : Line X i} (law : Laws A) (D : Transport A)
                    (B : Family A j) (δ : X → Dim Y) where
  open Model R S commands using (node; done; delay; request)
  open Pullback R δ D
  module Sδ = Substitute R S commands B δ
  open Sδ using (restricted; module RestrictStep; module M)
  B′ = restricted
  law′ = laws law
  module Old = Guard R S commands law D B
  module New = Guard R S commands law′ D′ B′
  open Compare D D′ σ
  module T = Old.T
  module T′ = New.T

  payload : Action B B′
  payload a refl x = x

  copy : Action T.computation T′.computation
  copy a refl = M.Point.lift (cube a) refl refl

  module Stable (K : U.Filling B) (K′ : V.Filling B′)
                (s : Compare.Preserved D D stay Old.unchanged K K)
                (s′ : Compare.Preserved D′ D′ stay New.unchanged K′ K′)
                (preserves : Preserved payload K K′) where
    module L = Old.Lift K s
    module N = New.Lift K′ s′

    at-stage : ∀ n → Action (T.stage n) (T′.stage n)
    at-stage n a refl = M.Point.go (cube a) refl refl n

    fields : ∀ n h → Action (T.branch n h) (T′.branch n h)
    fields n done = payload
    fields n delay = at-stage n
    fields n (request _) = at-stage n

    module Next (n : ℕ) = ChangeLayer R node law law′ D D′ σ
      {F = T.branch n} {G = T′.branch n} (fields n)

    finite : ∀ n → Preserved (at-stage n) (L.finite n) (N.finite n)
    finite zero m a h refl = refl
    finite (suc n) {r = r} {b = b} {c} m a h refl =
      trans (sym (aligned a _)) (Next.preserves n {K = L.layer n} {L = N.layer n} ok matched a h refl)
      where
        ok : ∀ q → Preserved (fields n q) (L.layer n q) (N.layer n q)
        ok done = preserves
        ok delay = finite n
        ok (request _) = finite n

        aligned : ∀ a {t} (z : U.Val (T.stage (suc n)) (input σ a) t) →
               Next.action n a refl z ≡ at-stage (suc n) a refl z
        aligned a (done , k) = refl
        aligned a (delay , k) = refl
        aligned a (request _ , k) = refl

        matched : Match (Next.action n) b c
        include matched = include m
        bottom matched v l = start-eq (source (sub δ) r (cube v)) _ _ (bottom m v l)
          where
            start-eq : ∀ {t u} (e : t ≡ u) x y → at-stage (suc n) v e x ≡ y → Next.action n v e x ≡ y
            start-eq refl x y p = trans (aligned v x) p
        side matched v l refl p q = trans (aligned v _) (side m v l refl p q)

    full : Preserved copy L.full N.full
    full {r = r} {b = b} {c} m a h refl = T′.Equality.ext λ n → finite n (matching n) a h refl
      where
        matching : ∀ n → Match (at-stage n) (L.Diagram.at-depth b n) (N.Diagram.at-depth c n)
        include (matching n) = include m
        bottom (matching n) v l = at-source′ (source (sub δ) r (cube v)) _ _ (bottom m v l)
          where
            at-source′ : ∀ {t u} (e : t ≡ u) x y → copy v e x ≡ y →
                         at-stage n v e (T.observe x n) ≡ T′.observe y n
            at-source′ refl x y p = cong (λ z → T′.observe z n) p
        side (matching n) v l refl p q = cong (λ z → T′.observe z n) (side m v l refl p q)

    transfer : ∀ w t → Arrow T.computation (pull δ w) t → Arrow T′.computation w t
    transfer w t g x = M.Point.lift w {t} refl {x} refl (g x)

    -- For any representation it suffices that reindexing commutes
    -- with restriction and with evaluation. Neither premise involves
    -- a box, a filler or equality between naturality witnesses.
    module Represented {k l} (P₀ : Product T.computation k) (Q₀ : Product T′.computation l)
                       (change : Change (sub δ) (Product.obj P₀) (Product.obj Q₀))
                       (natural-change : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                         (g : El (Product.obj P₀) (pull δ w) t) →
                         res (Product.obj Q₀) f e (apply change w refl g) ≡
                         apply change v refl (res (Product.obj P₀) (pull-map δ f) e g))
                       (evaluation : ∀ w t (g : El (Product.obj P₀) (pull δ w) t) x →
                         transfer w t (Product.call P₀ (pull δ w) t g) x ≡
                         Product.call Q₀ w t (apply change w refl g) x) where
      module P = Product P₀
      module Q = Product Q₀
      module I = L.Pi P₀
      module J = N.Pi Q₀

      module BoxPair {r φ} {b : Tube P.obj r φ}
                     {c : Tube Q.obj (coord (sub δ) r) (extent (sub δ) φ)}
                     (m : Matches change b c) where
        module E = U.Solve L.full (P.boundary b)
        module E′ = V.Solve N.full (Q.boundary c)

        now : ∀ w t (g : El P.obj (pull δ w) t) (g′ : El Q.obj w t) →
              apply change w refl g ≡ g′ → ∀ x →
              transfer w t (P.call (pull δ w) t g) x ≡ Q.call w t g′ x
        now w t g _ refl = evaluation w t g

        related : Match copy E.evaluated E′.evaluated
        include related a _ = tt
        bottom related a h = at-bottom (source (sub δ) r w)
          (cap (box b (pull δ w))) (cap (box c w)) (caps m w)
          where
            w = cube a
            at-bottom : ∀ {t u} (e : t ≡ u) (g : El P.obj (pull δ w) t)
                         (g′ : El Q.obj w u) → apply change w e g ≡ g′ →
                         copy a e (P.call (pull δ w) t g (travel D (input σ a) t)) ≡
                         Q.call w u g′ (travel D′ a u)
            at-bottom refl g g′ p = now w _ g g′ p _
        side related a h {t} refl p q = now (cube a) t
          (wall (box b (pull δ (cube a))) t p) (wall (box c (cube a)) t q)
          (walls m (cube a) refl p q) (travel D′ a t)

        result : ∀ w t x → transfer w t (run (op (I.Given.d b)) (pull δ w) t) x ≡
                           run (op (J.Given.d c)) w t x
        result w t x = transport-result (returns D′ a)
          (U.answer L.full E.evaluated (input σ a) tt t)
          (V.answer N.full E′.evaluated a tt t) (full related a tt {t} refl)
          where
            a = point w t x
            transport-result : ∀ {y z} (p : y ≡ z) (b : T.Trace (pull δ w) t y) (c : T′.Trace w t y) →
              M.Point.lift w {t} refl {y} refl b ≡ c →
              M.Point.lift w {t} refl {z} refl (subst (T.Trace (pull δ w) t) p b) ≡ subst (T′.Trace w t) p c
            transport-result refl b c h = h

      lift-equality : (g : Operation T.computation) (g′ : Operation T′.computation) →
        (∀ v u x → transfer v u (run g (pull δ v) u) x ≡ run g′ v u x) →
        ∀ w t → apply change w refl (P.abstract-op g (pull δ w) t) ≡ Q.abstract-op g′ w t
      lift-equality g g′ eq w t = Q.separate {w} {t}
        {apply change w refl (P.abstract-op g (pull δ w) t)} {Q.abstract-op g′ w t} λ {v} f {u} e x →
        let a = P.abstract-op g (pull δ w) t
            k = res P.obj (pull-map δ f) e a
        in trans (cong (λ h → Q.call v u h x) (natural-change f {t} e a))
          (trans (sym (evaluation v u k x))
          (trans (cong (M.Point.lift v {u} refl {x} refl) (P.beta g (pull-map δ f) {t} e x))
          (trans (eq v u x) (sym (Q.beta g′ f {t} e x)))))

      uniform : Preserves change I.kan J.kan
      uniform {r} {φ} {b} {c} m w {t} refl =
        lift-equality (op (I.Given.d b)) (op (J.Given.d c))
                      (BoxPair.result {r} {φ} {b} {c} m) w t

      module PullTube = ChangeTube {P = P.obj} {Q = Q.obj} δ change natural-change
      substitute = PullTube.substitute {K = I.kan} {L = J.kan} uniform

    module From (small : ∀ w t x → IsSet (Fib B w t x)) where
      module O = Old.Cubes small
      module H = New.Cubes (λ w → small (pull δ w))
      module P = Product O.Concrete.represent
      module Q = Product H.Concrete.represent

      pull-dim : ∀ {w v : World Y} {t : Coord w} {u : Coord v} →
                 AtDim {w = w} {v} t u → AtDim {w = pull δ w} {pull δ v} t u
      pull-dim (at-dim f e) = at-dim (pull-map δ f) e

      compose : ∀ {w v z : World Y} {t : Coord w} {u : Coord v} {l : Coord z}
                (f : AtDim {w = w} {v} t u) (g : AtDim {w = v} {z} u l) →
                pull-dim f ∙ pull-dim g ≡ pull-dim (f ∙ g)
      compose {t = t} (at-dim f e) (at-dim g p) =
        cong (λ b → at-dim (move _ b) (join-coord f g {t} e p)) (comp-map f g)

      change : Change (sub δ) O.functions H.functions
      fst (apply change w refl g) v u h = transfer v u (fst g (pull δ v) u (pull-dim h))
      snd (apply change w refl g) v u h z l k x y p =
        RestrictStep.trace (arrow k) (hit k) p
          (trans (snd g (pull δ v) u (pull-dim h) (pull δ z) l (pull-dim k) x y p)
            (cong (λ m → fst g (pull δ z) l m y) (compose h k)))

      natural-change : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                       (g : El O.functions (pull δ w) t) →
        res H.functions f e (apply change w refl g) ≡ apply change v refl (res O.functions (pull-map δ f) e g)
      natural-change {w} {v} f {t} {u} e g = H.Concrete.ext {v} {u}
        {res H.functions f e (apply change w refl g)}
        {apply change v refl (res O.functions (pull-map δ f) e g)} λ z l k x →
        cong (λ m → transfer z l (fst g (pull δ z) l m) x) (sym (compose (at-dim f e) k))

      evaluation : ∀ w t (g : El P.obj (pull δ w) t) x → transfer w t (P.call (pull δ w) t g) x ≡
                               Q.call w t (apply change w refl g) x
      evaluation w t g x = cong (λ a → transfer w t (fst g (pull δ w) t a) x)
        (cong (λ k → at-dim (move var k) (id-dim t)) (sym (unit-map w)))

      module Result = Represented O.Concrete.represent H.Concrete.represent
                                  change natural-change evaluation
      open Result public using (uniform; substitute; module PullTube)
