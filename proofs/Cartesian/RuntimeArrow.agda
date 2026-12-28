{-# OPTIONS --safe --without-K #-}

-- The guarded computation family over the graph of an argument. In
-- particular the type of a result mentions x, never its chosen backfill.
module Cartesian.RuntimeArrow where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; end; var; restrict)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Container using (IsSet; SetAt; ending; discrete; pair-set; pair-at; module SetRules)
open import Cartesian.Coherence using (Lifts; identity-lifts; module Functions; module Sum; module Tower)
open import Cartesian.Guarded using (Cut; cut; zero-kan; module Model)
open import Cartesian.GuardedLimit using (module Constant)
open import Cartesian.Dependent
open import Cartesian.Argument using (Domain; module Correct)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)
open Box

module Runtime (R : Rules) (S : Signature) (commands : IsSet (Command S))
               {X i j} {A : Line X i} (B : Family A j) where
  open Model R S commands
  open Derived R using (funext)

  branch : ℕ → Head → Family A j
  stage : ℕ → Family A j
  Fib (stage zero) _ _ _ = Cut
  push (stage zero) _ _ _ _ = cut
  Fib (stage (suc n)) w t x = Node.Value (λ s → Fib (branch n s) w t x)
  push (stage (suc n)) f e p (s , k) = s , push (branch n s) f e p ∘ k
  branch n done = B
  branch n delay = stage n
  branch n (request _) = stage n

  View : ∀ n w t → El A w t → Set j
  View n = Fib (stage n)

  tail : ∀ n s {w t x} → Fib (branch (suc n) s) w t x → Fib (branch n s) w t x
  drop : ∀ n {w t x} → View (suc n) w t x → View n w t x
  drop zero _ = cut
  drop (suc n) (s , k) = s , tail n s ∘ k
  tail n done = id
  tail n delay = drop n
  tail n (request _) = drop n

  square : ∀ n {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
           {x y} (p : res A f e x ≡ y) (z : View (suc n) w t x) →
           drop n (push (stage (suc n)) f e p z) ≡ push (stage n) f e p (drop n z)
  square zero f e p z = refl
  square (suc n) f e p (done , k) = refl
  square (suc n) f e p (delay , k) = cong (delay ,_) (funext λ u → square n f e p (k u))
  square (suc n) f e p (request c , k) =
    cong (request c ,_) (funext λ u → square n f e p (k u))

  record Trace (w : World X) (t : Coord w) (x : El A w t) : Set j where
    field
      observe : ∀ n → View n w t x
      truncate : ∀ n → drop n (observe (suc n)) ≡ observe n
  open Trace public

  computation : Family A j
  Fib computation = Trace
  observe (push computation f e p z) n = push (stage n) f e p (observe z n)
  truncate (push computation f e p z) n =
    trans (square n f e p (observe z (suc n))) (cong (push (stage n) f e p) (truncate z n))

  private
    cut-path : ∀ {a b : Cut {j}} (p : a ≡ b) → p ≡ refl
    cut-path refl = refl

  -- The same lift also works in a context extended by a generic input.
  lift : ∀ n w t x → Lifts (drop n {w} {t} {x})
  lift zero w t x _ p = refl , sym (cut-path p)
  lift (suc n) w t x = Sum.lift (discrete node)
    {Y = λ s → Cartesian.Container.Pos node s → Fib (branch (suc n) s) w t x}
    {Z = λ s → Cartesian.Container.Pos node s → Fib (branch n s) w t x}
    (λ s k → tail n s ∘ k)
    (λ s → Functions.branches R {f = tail n s} (next s))
    where
      next : ∀ s → Lifts (tail n s {w} {t} {x})
      next done = identity-lifts
      next delay = lift n w t x
      next (request _) = lift n w t x

  module Equality {w t x} where
    module E = Tower R (λ n → View n w t x) (λ n → drop n)
    enough : {a b : Trace w t x} (e : observe a ≡ observe b) →
             subst E.Edge e (truncate a) ≡ truncate b → a ≡ b
    enough {record { observe = a ; truncate = p }}
           {record { observe = .a ; truncate = .p }} refl refl = refl

    ext : {a b : Trace w t x} → (∀ n → observe a n ≡ observe b n) → a ≡ b
    ext {a} {b} h = enough (fst P.chosen) P.coherent
      where module P = E.Align (truncate a) (truncate b) h (λ n → lift n w t x)

  -- Only external equality of cells. This says nothing about
  -- the paths represented by a cube of return values.
  -- A single trace has unique paths whenever its own observations
  -- do. This also applies to a silent trace with higher return type.
  trace-at : ∀ w t x (a : Trace w t x) → (∀ n → SetAt (observe a n)) → SetAt a
  trace-at w t x a points refl q = trans (sym (round refl)) (trans
    (cong (cong unpack) (packed refl (cong pack q))) (round q))
    where
      open SetRules R
      Seq = (n : ℕ) → View n w t x
      Edge : Seq → Set j
      Edge y = ∀ n → drop n (y (suc n)) ≡ y n
      pack : Trace w t x → Σ Seq Edge
      pack z = observe z , truncate z
      packed : SetAt (pack a)
      packed = pair-at (pi-at points) (pi-at λ n → prop (ending (points n)))
      unpack : Σ Seq Edge → Trace w t x
      observe (unpack z) = fst z
      truncate (unpack z) = snd z
      round : ∀ {b} (p : a ≡ b) → cong unpack (cong pack p) ≡ p
      round refl = refl

  module Cubes (small : ∀ w t x → IsSet (Fib B w t x)) where
    open SetRules R
    views : ∀ n w t x → IsSet (View n w t x)
    views zero w t x = prop (λ _ _ → refl)
    views (suc n) w t x = pair-set (discrete node) λ s → pi λ _ → at-head s
      where
        at-head : ∀ s → IsSet (Fib (branch n s) w t x)
        at-head done = small w t x
        at-head delay = views n w t x
        at-head (request _) = views n w t x

    traces : ∀ w t x → IsSet (Trace w t x)
    traces w t x {a} = trace-at w t x a (λ n → views n w t x)

  module Structure (a : Section A) (law : Laws (along B a)) where
    layers : ∀ n s → Laws (along (branch n s) a)
    finite : ∀ n → Laws (along (stage n) a)
    unit (finite zero) w t cut = refl
    comp (finite zero) f g p q cut = refl
    finite (suc n) = Node.laws {A = λ s → along (branch n s) a} R (layers n)
    layers n done = law
    layers n delay = finite n
    layers n (request _) = finite n

    laws : Laws (along computation a)
    unit laws w t c = Equality.ext λ n → unit (finite n) w t (observe c n)
    comp laws f g p q c = Equality.ext λ n → comp (finite n) f g p q (observe c n)

  module Along (a : Section A) (K : Kan (along B a)) where
    layer : ∀ n s → Kan (along (branch n s) a)
    fill-stage : ∀ n → Kan (along (stage n) a)
    fill-stage zero = zero-kan
    fill-stage (suc n) = Node.kan {A = λ s → along (branch n s) a} R (layer n)
    layer n done = K
    layer n delay = fill-stage n
    layer n (request _) = fill-stage n

    down : ∀ n → Change fixed (along (stage (suc n)) a) (along (stage n) a)
    apply (down n) w refl = drop n

    unchanged : Change fixed (along B a) (along B a)
    apply unchanged w refl y = y

    out : ∀ n s → Change fixed (along (branch (suc n) s) a) (along (branch n s) a)
    out n done = unchanged
    out n delay = down n
    out n (request _) = down n

    module Stable (stable : Preserves unchanged K K) where
      coherent : ∀ n → Preserves (down n) (fill-stage (suc n)) (fill-stage n)
      coherent zero m w refl = refl
      coherent (suc n) {b = b} {c} m w refl =
        trans (sym (point w _)) (M.preserves R {K = layer (suc n)} {L = layer n} steps matched w refl)
        where
          module M = Node.Map (out n)
          steps : ∀ s → Preserves (out n s) (layer (suc n) s) (layer n s)
          steps done = stable
          steps delay = coherent n
          steps (request _) = coherent n
          point : ∀ v {t} (z : View (suc (suc n)) v t (val a v t)) →
                  apply M.action v refl z ≡ drop (suc n) z
          point v (done , k) = refl
          point v (delay , k) = refl
          point v (request _ , k) = refl
          matched : Matches M.action b c
          caps matched v = trans (point v _) (caps m v)
          walls matched v refl h k = trans (point v _) (walls m v refl h k)

      module Diagram {r φ} (b : Tube (along computation a) r φ) where
        at-depth : ∀ n → Tube (along (stage n) a) r φ
        cap (box (at-depth n) w) = observe (cap (box b w)) n
        wall (box (at-depth n) w) t h = observe (wall (box b w) t h) n
        attach (box (at-depth n) w) h = cong (λ z → observe z n) (attach (box b w) h)
        agree (box (at-depth n) w) t h k = cong (λ z → observe z n) (agree (box b w) t h k)
        base-res (at-depth n) f = cong (λ z → observe z n) (base-res b f)
        wall-res (at-depth n) f e h k = cong (λ z → observe z n) (wall-res b f e h k)

        matches : ∀ n → Matches (down n) (at-depth (suc n)) (at-depth n)
        caps (matches n) w = truncate (cap (box b w)) n
        walls (matches n) w {t} refl h k = trans (truncate (wall (box b w) t h) n)
                                                 (agree (box (at-depth n) w) t h k)

        solution : ∀ w t → Trace w t (val a w t)
        observe (solution w t) n = fill (fill-stage n (at-depth n)) w t
        truncate (solution w t) n = coherent n (matches n) w refl

      kan : Kan (along computation a)
      fill (kan b) = Diagram.solution b
      same (kan b) w = Equality.ext λ n → same (fill-stage n (Diagram.at-depth b n)) w
      on-wall (kan b) w t p = Equality.ext λ n → on-wall (fill-stage n (Diagram.at-depth b n)) w t p
      natural (kan b) f e = Equality.ext λ n → natural (fill-stage n (Diagram.at-depth b n)) f e

  module ArrowKan (K : Kan A) (L : ∀ a → Kan (along B a))
                  (stable : ∀ a → Preserves (Along.unchanged a (L a)) (L a) (L a)) where
    returns : ∀ a → Kan (along computation a)
    returns a = Along.Stable.kan a (L a) (stable a)

    module Apply {r φ} (b : Boundary computation r φ) = Fill K returns b

-- Map a single trace along its result map. Source and target indices
-- can come from different diagrams or different generic fibres.
module TraceMap (R : Rules) (S : Signature) (commands : IsSet (Command S))
                {X Y i j k l} {A : Line X i} {A′ : Line Y k} (B : Family A j) (B′ : Family A′ l)
                {w t x v u y} (transform : Fib B w t x → Fib B′ v u y) where
  open Model R S commands
  open Derived R using (funext)
  module U = Runtime R S commands B using (Trace; View; branch; drop; observe; truncate)
  module V = Runtime R S commands B′ using (Trace; View; branch; drop; observe; truncate)

  go : ∀ n → U.View n w t x → V.View n v u y
  part : ∀ n s → Fib (U.branch n s) w t x → Fib (V.branch n s) v u y
  go zero _ = cut
  go (suc n) (s , z) = s , part n s ∘ z
  part n done = transform
  part n delay = go n
  part n (request _) = go n

  square : ∀ n z → V.drop n (go (suc n) z) ≡ go n (U.drop n z)
  square zero z = refl
  square (suc n) (done , z) = refl
  square (suc n) (delay , z) = cong (delay ,_) (funext λ i → square n (z i))
  square (suc n) (request q , z) = cong (request q ,_) (funext λ i → square n (z i))

  lift : U.Trace w t x → V.Trace v u y
  V.observe (lift z) n = go n (U.observe z n)
  V.truncate (lift z) n =
    trans (square n (U.observe z (suc n))) (cong (go n) (U.truncate z n))

-- Restricting a trace before or after mapping its return value.
-- Neither operation inspects a command or evaluates its continuation.
module TraceLaws (R : Rules) (S : Signature) (commands : IsSet (Command S))
                 {X Y i j k l} {A : Line X i} {A′ : Line Y k}
                 (B : Family A j) (B′ : Family A′ l) where
  open Model R S commands using (done; delay; request)
  open Derived R using (funext)
  module U = Runtime R S commands B using (module Equality; computation; observe; stage)
  module V = Runtime R S commands B′ using (module Equality; computation; observe; stage)
  module M = TraceMap R S commands B B′

  module Post {w t x v z} (f : v ⇒ z) {u h} (e : act-dim (ren f) u ≡ h)
              {y y′} (p : res A′ f e y ≡ y′) (g : Fib B w t x → Fib B′ v u y) where
    module L = M {w} {t} {x} {v} {u} {y} g
    module N = M {w} {t} {x} {z} {h} {y′} (push B′ f e p ∘ g)
    step : ∀ n a → push (V.stage n) f e p (L.go n a) ≡ N.go n a
    step zero _ = refl
    step (suc n) (done , k) = refl
    step (suc n) (delay , k) = cong (delay ,_) (funext λ r → step n (k r))
    step (suc n) (request c , k) = cong (request c ,_) (funext λ r → step n (k r))

    exact : ∀ a → push V.computation f e p (L.lift a) ≡ N.lift a
    exact a = V.Equality.ext λ n → step n (U.observe a n)

  module Pre {w v z} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
             {x x′} (p : res A f e x ≡ x′) {h y} (g : Fib B v u x′ → Fib B′ z h y) where
    module L = M {w} {t} {x} {z} {h} {y} (g ∘ push B f e p)
    module N = M {v} {u} {x′} {z} {h} {y} g
    step : ∀ n a → L.go n a ≡ N.go n (push (U.stage n) f e p a)
    step zero _ = refl
    step (suc n) (done , k) = refl
    step (suc n) (delay , k) = cong (delay ,_) (funext λ r → step n (k r))
    step (suc n) (request c , k) = cong (request c ,_) (funext λ r → step n (k r))

    exact : ∀ a → L.lift a ≡ N.lift (push U.computation f e p a)
    exact a = V.Equality.ext λ n → step n (U.observe a n)

  module Round {w t x v u y} (f : Fib B w t x → Fib B′ v u y)
               (g : Fib B′ v u y → Fib B w t x) (back-at : ∀ a → g (f a) ≡ a) where
    module L = M {w} {t} {x} {v} {u} {y} f
    module N = TraceMap R S commands B′ B {v} {u} {y} {w} {t} {x} g
    step : ∀ n a → N.go n (L.go n a) ≡ a
    step zero _ = refl
    step (suc n) (done , k) = cong (done ,_) (funext λ r → back-at (k r))
    step (suc n) (delay , k) = cong (delay ,_) (funext λ r → step n (k r))
    step (suc n) (request c , k) = cong (request c ,_) (funext λ r → step n (k r))

    exact : ∀ a → N.lift (L.lift a) ≡ a
    exact a = U.Equality.ext λ n → step n (U.observe a n)

-- A square for independent runs, including a change of the ambient
-- cube. The result map is derived solely from the map on payloads.
module Recompute (R : Rules) (S : Signature) (commands : IsSet (Command S))
                 {X Y i j k l} {d : Index X Y}
                 {A : Line X i} {A′ : Line Y k} {B : Family A j} {B′ : Family A′ l}
                 (f : Change d A A′)
                 (g : ∀ w {t u} (e : link d w t u) {x y} →
                      apply f w e x ≡ y → Fib B (back d w) t x → Fib B′ w u y) where
  open Model R S commands
  open Derived R using (funext)
  module U = Runtime R S commands B using (module Along; module ArrowKan; module Equality; computation; observe; stage; branch)
  module V = Runtime R S commands B′ using (module Along; module ArrowKan; module Equality; computation; observe; stage; branch)
  module Payload = Compare {B = B} {B′ = B′} f g

  module Point (w : World Y) {t u} (e : link d w t u) {x y} (p : apply f w e x ≡ y) =
    TraceMap R S commands B B′ {back d w} {t} {x} {w} {u} {y} (g w e p)

  module Program = Compare {B = U.computation} {B′ = V.computation} f Point.lift

  module Stable {a a′} (h : Payload.Related a a′)
                (K : Kan (along B a)) (L : Kan (along B′ a′))
                (same-K : Preserves (U.Along.unchanged a K) K K)
                (same-L : Preserves (V.Along.unchanged a′ L) L L)
                (law : Preserves (Payload.move-result h) K L) where
    module F = U.Along a K
    module G = V.Along a′ L
    module M = F.Stable same-K
    module N = G.Stable same-L

    step : ∀ n → Change d (along (U.stage n) a) (along (V.stage n) a′)
    apply (step n) w e = Point.go w e (h w e) n

    field-map : ∀ n s → Change d (along (U.branch n s) a) (along (V.branch n s) a′)
    apply (field-map n s) w e = Point.part w e (h w e) n s

    one : ∀ n → Preserves (step n) (F.fill-stage n) (G.fill-stage n)
    one zero m w e = refl
    one (suc n) = Node.Map.preserves (field-map n) R {K = F.layer n} {L = G.layer n} λ where
      done → law
      delay → one n
      (request _) → one n

    all : Preserves (Program.move-result h) M.kan N.kan
    all {b = b} {c} m w e = V.Equality.ext λ n → one n (matches n) w e
      where
        matches : ∀ n → Matches (step n) (M.Diagram.at-depth b n) (N.Diagram.at-depth c n)
        caps (matches n) v = cong (λ z → V.observe z n) (caps m v)
        walls (matches n) v a p q = cong (λ z → V.observe z n) (walls m v a p q)

-- Actual Cartesian substitutions, with no restriction on contractions.
module Substitute (R : Rules) (S : Signature) (commands : IsSet (Command S))
                  {X Y i j} {A : Line X i} (B : Family A j)
                  (δ : X → Dim Y) where
  open Reindex B δ public hiding (module C)

  module M = Recompute R S commands {B = B} {B′ = restricted} (restriction δ A) move-value

  private
    open Model R S commands using (done; delay; request)
    open Derived R using (funext)
    module U = M.U
    module V = M.V

  module RestrictStep {w v : World Y} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                      {x y} (p : res (reindex δ A) f e x ≡ y) where
    α = pull-map δ f
    module P = M.Point w {t} refl {x} refl
    module Q = M.Point v {u} refl {y} refl

    step : ∀ n z → push (V.stage n) f e p (P.go n z) ≡
                   Q.go n (push (U.stage n) α e p z)
    step zero z = refl
    step (suc n) (done , k) = refl
    step (suc n) (delay , k) = cong (delay ,_) (funext λ a → step n (k a))
    step (suc n) (request q , k) = cong (request q ,_) (funext λ a → step n (k a))

    trace : ∀ {z z′} → push U.computation α e p z ≡ z′ →
            push V.computation f e p (P.lift z) ≡ Q.lift z′
    trace {z} refl = V.Equality.ext λ n → step n (U.observe z n)

  -- Build the restricted boundary, including walls with no witness in
  -- the original generic context. All comparisons are on elements.
  module PullBoundary {r φ} (b : Boundary U.computation r φ) where
    private
      side = Pull.original {A = A} δ φ
      copy : ∀ w t → Arrow U.computation (pull δ w) t → Arrow V.computation w t
      copy w t z x = M.Point.lift w {t} refl {x} refl (z x)

      lower-at : ∀ r (a : Boundary U.computation r φ) w →
                  Arrow V.computation w (start (act-dim δ r) w)
      lower-at (end _) a w = copy w _ (cap (face a (pull δ w)))
      lower-at (var _) a w = copy w _ (cap (face a (pull δ w)))

    tube : ∀ r → Boundary U.computation r φ →
           Boundary V.computation (act-dim δ r) (restrict δ φ)
    cap (face (tube r a) w) = lower-at r a w
    wall (face (tube r a) w) t h = copy w t (wall (face a (pull δ w)) t (side w h))
    attach (face (tube (end _) a) w) h =
      cong (copy w _) (attach (face a (pull δ w)) (side w h))
    attach (face (tube (var _) a) w) h =
      cong (copy w _) (attach (face a (pull δ w)) (side w h))
    agree (face (tube r a) w) t h k = cong (copy w t) (agree (face a (pull δ w)) t (side w h) (side w k))
    lower (tube (end _) a) f p =
      RestrictStep.trace f refl p (lower a (pull-map δ f) p)
    lower (tube (var i) a) f p =
      RestrictStep.trace f (at-source f (δ i)) p (lower a (pull-map δ f) p)
    sides (tube r a) {w} {v} f e p h k =
      RestrictStep.trace f e p (sides a (pull-map δ f) e p (side w h) (side v k))

    restricted-box = tube r b
    module Pair = M.Program.Boxes b restricted-box
    matches : Pair.Agree
    Pair.Agree.bottom matches w p = bottom r b w p
      where
        bottom : ∀ r (a : Boundary U.computation r φ) w {x y}
                 (q : apply (restriction δ A) w (source (sub δ) r w) x ≡ y) →
                 M.Point.lift w (source (sub δ) r w) q (cap (face a (pull δ w)) x) ≡ lower-at r a w y
        bottom (end _) a w refl = refl
        bottom (var _) a w refl = refl
    Pair.Agree.side matches w {t} refl {x} refl h k =
      cong (M.Point.lift w {t} refl {x} refl) (cong (λ z → z x) (agree (face b (pull δ w)) t h (side w k)))

  -- The hypotheses here concern the domain and the *pure* displayed
  -- result family. There is no assumption of a Kan runtime arrow, of
  -- termination, or of proof irrelevance for either argument or result.
  module Uniform (D : Domain A) (D′ : Domain (reindex δ A))
                 (p : Preserves (restriction δ A) (Domain.K D) (Domain.K D′))
                 (L : ∀ a → Kan (along B a)) (L′ : ∀ a → Kan (along restricted a))
                 (sL : ∀ a → Preserves (U.Along.unchanged a (L a)) (L a) (L a))
                 (sL′ : ∀ a → Preserves (V.Along.unchanged a (L′ a)) (L′ a) (L′ a))
                 {r φ} (b : Boundary U.computation r φ) (s : Dim X) (x : Input A s) where
    module F = Correct R D
    module G = Correct R D′
    module C = PullBoundary b
    module First = U.ArrowKan F.aligned L sL
    module Second = V.ArrowKan G.aligned L′ sL′
    module Applied = F.Application First.returns b s x
    module Pure = Stability L L′

    -- The new input can be independently presented. Its values must
    -- coincide with the restriction, with the indicated paths.
    module Again (y : Input (reindex δ A) (act-dim δ s))
                 (m : Matches (restriction δ A) x y) where
      module Result = C.Pair.Again F.aligned G.aligned First.returns Second.returns s x y
      module H = Graph Result.U.a

      private
        e = source (sub δ) s
        old : M.Payload.Related Result.U.a Result.V.a
        old = p m
        module Fix (w : World Y) = G.CompareAt y w (old w (e w))
          (trans (cong (apply (restriction δ A) w (e w)) (same (Domain.K D x) (pull δ w))) (caps m w))

        graph : H.Points
        graph w t = val Result.V.a w t , trans (old w {t} refl) (Fix.post w t)

      adjusted : M.Payload.Related Result.U.a Result.V.a
      adjusted = H.paths graph (moves Result.V.a)

      private
        agrees : ∀ w {t u} (q : t ≡ u) → adjusted w q ≡ trans (old w q) (Fix.post w u)
        agrees w refl = refl
        triangle : ∀ w →
          trans (adjusted w (e w)) (same (Domain.K D′ y) w) ≡
          trans (cong (apply (restriction δ A) w (e w)) (same (Domain.K D x) (pull δ w))) (caps m w)
        triangle w = trans (cong (λ q → trans q (same (Domain.K D′ y) w)) (agrees w (e w)))
                           (Fix.triangle w)

      Compatible = Preserves (M.Payload.move-result adjusted) (L Result.U.a) (L′ Result.V.a)

      commute : Compatible → ∀ w →
        M.Point.lift w (e w) (caps m w) (Result.U.result (pull δ w)) ≡ Result.V.result w
      commute compatible w = Result.commute C.matches adjusted proof w (caps m w) (triangle w)
        where
          proof = M.Stable.all adjusted (L Result.U.a) (L′ Result.V.a)
                    (sL Result.U.a) (sL′ Result.V.a) compatible

      compatible : Pure.Direct → Compatible
      compatible direct = Pure.change R direct Result.U.a graph (moves Result.V.a)

      reapply : Pure.Direct → ∀ w →
        M.Point.lift w (e w) (caps m w) (Result.U.result (pull δ w)) ≡ Result.V.result w
      reapply direct = commute (compatible direct)

    module Pulled = Again (Pull.tube δ x) (Pull.matches δ x)
    substitute = Pulled.reapply

-- With a fixed domain, restriction keeps the argument literally
-- unchanged. In this case the whole dependent function is itself a
-- Line. Each B x may still vary along dimensions, with arbitrary paths
-- between indices. No section witness is part of an argument.
module Fixed (R : Rules) (S : Signature) (commands : IsSet (Command S))
             {X i j} {A : Set i} (B : A → Line X j) where
  open Derived R using (funext)
  module T (x : A) = Constant R S commands (B x)

  arrow : Line X (i ⊔ j)
  El arrow w t = (x : A) → El (T.C.all x) w t
  res arrow f e g x = res (T.C.all x) f e (g x)

  module Build (K : ∀ x → Kan (B x)) (stable : ∀ x → Preserves (T.forget x) (K x) (K x)) where
    module F (x : A) = T.Fill x (K x) (stable x)

    laws : (∀ x → Laws (B x)) → Laws arrow
    unit (laws l) w t g = funext λ x → unit (F.laws x (λ _ → l x)) w t (g x)
    comp (laws l) f g e d h = funext λ x → comp (F.laws x (λ _ → l x)) f g e d (h x)

    at : ∀ {r φ} → Tube arrow r φ → ∀ x → Tube (T.C.all x) r φ
    cap (box (at b x) w) = cap (box b w) x
    wall (box (at b x) w) t p = wall (box b w) t p x
    attach (box (at b x) w) p = cong (λ g → g x) (attach (box b w) p)
    agree (box (at b x) w) t p q = cong (λ g → g x) (agree (box b w) t p q)
    base-res (at b x) f = cong (λ g → g x) (base-res b f)
    wall-res (at b x) f e p q = cong (λ g → g x) (wall-res b f e p q)

    kan : Kan arrow
    fill (kan b) w t x = fill (F.kan x (at b x)) w t
    same (kan b) w = funext λ x → same (F.kan x (at b x)) w
    on-wall (kan b) w t h = funext λ x → on-wall (F.kan x (at b x)) w t h
    natural (kan b) f e = funext λ x → natural (F.kan x (at b x)) f e

    module Restrict {Y} (δ : X → Dim Y) (L : ∀ x → Kan (reindex δ (B x)))
                    (p : ∀ x → Preserves (restriction δ (B x)) (K x) (L x))
                    {r φ} (b : Tube arrow r φ) (w : World Y) (t : Coord w) where
      module AtInput (x : A) = F.Restrict x δ (λ _ → L x) (λ _ → p x) (at b x) w t

      again : El arrow (pull δ w) t
      again x = AtInput.again x

      substitute : fill (kan b) (pull δ w) t ≡ again
      substitute = funext AtInput.substitute
