{-# OPTIONS --safe --without-K #-}

-- Two runs from the empty heap. The only recursive calls in the
-- object programs are through mutable addresses, never Agda recursion.
module Cartesian.StoreExamples where

open import Foundation hiding (here)
open import Cartesian.Faces using (end; var; diagonal)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform hiding (extend; env)
open import Cartesian.GuardedExamples using (bits; bits-kan; label; sub-law)
open import Cartesian.Store
open import Cartesian.StoreExecution using (module Semantics)
open import Cartesian.StoreExtension using (module Future; module Filling)
open import Cartesian.Execution using (module Run)
open import PathRules using (Rules; module Derived)
import Task.Tree
import Purity.Partial as P
open Box

-- Six code labels. Only boot and answer need no captured reference.
private
  Label = Slot 6
  pattern boot = inl tt
  pattern install = inr (inl tt)
  pattern enter = inr (inr (inl tt))
  pattern loop = inr (inr (inr (inl tt)))
  pattern revisit = inr (inr (inr (inr (inl tt))))
  pattern answer = inr (inr (inr (inr (inr (inl tt)))))

  links : Label → Set
  links boot = ⊥
  links answer = ⊥
  links _ = ⊤

  layout : Layout
  layout = record { Code = Label ; discrete = slot-set 6 ; Links = links ; Fields = λ _ → Bool }

  swap : Bool → Bool
  swap false = true
  swap true = false

module Example (R : Rules) where
  open Machine R layout

  private
    single : ∀ {V : Set} → V → ⊤ → V
    single x _ = x

    result : ∀ {V : Set} → (Bool → Bool) → Closure V Bool
    result env = (answer , (λ ())) , env

    another : Instruction loop
    another = allocate (close (result swap)) ((revisit , single (inr tt)) , id)

  -- The first allocation gives us r. Install in r a closure capturing r.
  -- Invoke it with true. It allocates a decoy cell whose values are
  -- swapped. Its continuation must call the original r with false.
  body : Bool → Body
  body _ boot _ = allocate (close (result swap)) ((install , single (inl tt)) , id)
  body _ install _ = write tt (close ((loop , id) , id)) ((enter , id) , id)
  body _ enter b = call tt b
  body true loop _ = another
  body false loop true = another
  body _ revisit _ = call tt false
  -- On the second call either replace the self-reference and return
  -- through it, or keep allocating fresh decoys before the next call.
  body false loop false = write tt (close (result id)) ((enter , id) , id)
  body _ answer _ = finish

  module Finite = Semantics R layout (body false)
  module Forever = Semantics R layout (body true)
  module F = Finite.Direct Bool
  module G = Forever.Direct Bool

  initial : (Bool → Bool) → F.State
  initial env = 0 , true , ((boot , (λ ())) , env) , (λ ())

  final : (Bool → Bool) → F.State
  final env = 2 , false , result env , heap
    where
      heap : Heap 2 Bool
      heap (inl _) = result (env ∘ swap)
      heap (inr (inl _)) = result env

  private
    open Derived R using (funext)

    answer-env : ∀ {env} {f : ⊥ → Slot 2} → ((answer , f) , env) ≡ result {Slot 2} env
    answer-env = cong (λ k → (answer , k) , _) (funext (λ ()))

    exact : ∀ env {f : ⊥ → Slot 2} {h : Heap 2 Bool} →
            h (inl tt) ≡ result (env ∘ swap) → h (inr (inl tt)) ≡ result env →
            (2 , false , ((answer , f) , env) , h) ≡ final env
    exact env p q = cong₂ (λ k h → 2 , false , k , h) answer-env
      (funext λ { (inl _) → p ; (inr (inl _)) → q })

    after : ℕ → F.State → P.Observation Task.Tree.∅ F.State
    after zero z = P.result z
    after (suc n) z = P.delay (after n z)

  -- Seven actual transitions. Compare both cells and every capture.
  returns : ∀ env → P.observe (P.silent-probe 8) F.step (initial env) ≡ after 7 (final env)
  returns env = cong (after 7) (exact env answer-env answer-env)

  -- In the second program, at every visit to loop there is an actual
  -- stored closure whose free variable points back to its own cell.
  module Growing where
    self : ∀ {n} → Slot n → (Bool → Bool) → Closure (Slot n) Bool
    self r env = (loop , single r) , env

    record Live : Set where
      constructor live
      field
        size : ℕ
        arg : Bool
        addr : Slot size
        env : Bool → Bool
        heap : Heap size Bool
        cycle : heap addr ≡ self addr env

      state : G.State
      state = size , arg , self addr env , heap
    open Live

    data Steps : ℕ → G.State → G.State → Set where
      idle : ∀ {x} → Steps 0 x x
      more : ∀ {n x y z} → G.step x ≡ P.tick y → Steps n y z → Steps (suc n) x z

    -- The initial cell is allocated before it is overwritten with
    -- the closure that captures it. No cyclic input is postulated.
    installed : (Bool → Bool) → Live
    installed e = live 1 true (inl tt) e h refl
      where
        seed = rename (λ ()) e (result {⊥} swap)
        h : Heap 1 Bool
        h = Update.put {n = 1} (grow {n = 0} (λ ()) seed) (inl tt) (self (inl tt) e)

    initialized : ∀ e → Steps 3 (initial e) (state (installed e))
    initialized e = more refl (more refl (more refl idle))

    next : Live → Live
    next d = live (suc (size d)) false (inr (addr d)) (env d)
                  (grow (heap d) (rename (single (addr d)) (env d) (result swap)))
                  (cong weaken (cycle d))

    reload : ∀ d → G.step (suc (size d) , arg d ,
              ((revisit , single (addr (next d))) , env d) , heap (next d)) ≡ P.tick (state (next d))
    reload d = cong (λ k → P.tick (suc (size d) , false , k , heap (next d))) (cycle (next d))

    rounds : ℕ → ℕ
    rounds zero = zero
    rounds (suc n) = suc (suc (rounds n))

    grows : ∀ n d → Σ G.State λ z → Steps (rounds n) (state d) z × (fst z ≡ n + size d)
    grows zero d = state d , idle , refl
    grows (suc n) d with grows n (next d)
    ... | z , trace , count = z , more refl (more (reload d) trace) , trans count (add n)
      where
        add : ∀ m → m + suc (size d) ≡ suc (m + size d)
        add zero = refl
        add (suc m) = cong suc (add m)

    unbounded : ∀ n e → Σ G.State λ z →
                  Steps (3 + rounds n) (initial e) z × (fst z ≡ n + 1)
    unbounded n e with grows n (installed e)
    ... | z , trace , count = z , more refl (more refl (more refl trace)) , count

    private
      Silent : ℕ → G.State → Set
      Silent n x = P.observe (P.silent-probe n) G.step x ≡ P.delays n

      prepend : ∀ {j x y} → Steps j x y → ∀ n → Silent n y → Silent (j + n) x
      prepend idle n h = h
      prepend (more e rest) n h rewrite e = cong P.delay (prepend rest n h)

      forever : ∀ n d → Silent n (state d)
      forever zero d = refl
      forever (suc zero) d = refl
      forever (suc (suc n)) d = prepend {j = 2} {x = state d} {y = state (next d)}
        (more refl (more (reload d) idle)) n (forever n (next d))

    diverges : ∀ e → P.Diverges G.step (initial e)
    diverges e zero = refl
    diverges e (suc zero) = refl
    diverges e (suc (suc zero)) = refl
    diverges e (suc (suc (suc n))) = prepend (initialized e) n (forever n (installed e))

    -- The same divergence is observable in a future heap, even when
    -- every captured bit is converted and an unrelated function is live.
    module Later = Future R layout (body true) swap
    later : ∀ e v → P.Diverges G.step (Later.add (initial e) v)
    later e v = fst (Later.divergence (Later.added (initial e) v)) (diverges e)

    private
      open P.Termination using (Certificate; reduces; interacts) renaming (returns to stopped)

      tail : ∀ {x y} → G.step x ≡ P.tick y → P.Diverges G.step x → P.Diverges G.step y
      tail {x} eq d n = strip (d (suc n)) eq
        where
          strip : P.observe (P.silent-probe (suc n)) G.step x ≡ P.delays (suc n) →
                  ∀ {z} → G.step x ≡ P.tick z →
                  P.observe (P.silent-probe n) G.step z ≡ P.delays n
          strip p e rewrite e = unpack p
            where
              unpack : ∀ {a b : P.Observation Task.Tree.∅ G.State} → P.delay a ≡ P.delay b → a ≡ b
              unpack refl = refl

      impossible : ∀ {x} → Certificate G.step x → P.Diverges G.step x → ⊥
      impossible {x} (stopped v e) d = clash (d 1)
        where
          clash : P.observe (P.silent-probe 1) G.step x ≡ P.delays 1 → ⊥
          clash p rewrite e = different p
            where
              different : P.result {S = Task.Tree.∅} v ≡ P.delays 1 → ⊥
              different ()
      impossible (reduces y e c) d = impossible c (tail e d)
      impossible (interacts () _ _ _) _

    no-certificate : ∀ e → ¬ Certificate G.step (initial e)
    no-certificate e c = impossible c (diverges e)

  -- A separate two-cell cycle. Each closure has exactly one link,
  -- pointing at the other cell. Every call must reload the other entry.
  module Mutual where
    a b : Slot 2
    a = inl tt
    b = inr (inl tt)

    jump : Slot 2 → Closure (Slot 2) Bool
    jump r = (enter , single r) , id

    heap : Heap 2 Bool
    heap (inl _) = jump b
    heap (inr (inl _)) = jump a

    enter-at : Slot 2 → G.State
    enter-at r = 2 , false , jump r , heap

    first : G.step (enter-at a) ≡ P.tick (enter-at b)
    first = refl

    second : G.step (enter-at b) ≡ P.tick (enter-at a)
    second = refl

    -- Copy a live closure through a captured reference. The fresh cell
    -- receives its code and its link to b, shifted past the allocation.
    private
      module Caller = G.Enter 2 false (jump a) heap
      copied = Caller.perform (allocate (fetch tt) ((enter , single (inl tt)) , id))

    copied-link : copied ≡ P.tick (3 , false , ((enter , single (inl tt)) , id) ,
                                  grow heap (jump b))
    copied-link = refl

    target : grow heap (jump b) (inl tt) ≡ ((enter , single (inr b)) , id)
    target = refl

    diverges : P.Diverges G.step (enter-at a)
    diverges zero = refl
    diverges (suc zero) = refl
    diverges (suc (suc n)) = cong P.delay (cong P.delay (diverges n))

  -- Transport *the computation*, not just its initial argument.
  -- Read it back using the direct interpreter's observation type.
  module Move (repeat : Bool) where
    module E = Semantics R layout (body repeat)
    module M = Run R memory (program (body repeat)) (bits {X = Bool})
    stable : Preserves M.Value.forget bits-kan bits-kan
    stable {r} m w {t} refl = cong (λ x → label t (label (start r w) x)) (caps m w)
    module K = M.Fill bits-kan stable
    module State = Operations K.state-kan
    module Output = Operations K.run-kan

    boot-frame : Frame
    boot-frame = 0 , true , λ _ → boot , (λ ())

    capture : (Bool → Bool) → Place boot-frame → Bool
    capture f p = f (snd p)

    input : Tube M.states (end false) State.vacant
    input = State.empty-tube (λ _ → boot-frame , capture id) (λ _ → refl)

    transported = Output.coerce (K.boundary input) (end true) generic

    -- The control and address graph do not change under transport.
    -- Each captured bit crosses the line exactly once.
    memory-law : State.coerce input (end true) generic ≡ (boot-frame , capture swap)
    memory-law = cong (boot-frame ,_) (funext λ { (r , true) → refl ; (r , false) → refl })

    run-law : transported ≡ M.run {generic} {end true} (boot-frame , capture swap)
    run-law = trans (sym (K.commute input generic (end true))) (cong M.run memory-law)

    private
      module D = E.Direct Bool
      initial-law : D.decode boot-frame (capture swap) ≡ initial swap
      initial-law = cong₂ (λ c h → 0 , true , c , h)
        (cong (λ u → (boot , u) , swap) (funext (λ ()))) (funext (λ ()))

    module Target = Filling.AtTarget R layout (body repeat) (bits {X = Bool})
      bits-kan stable input generic (end true)
    module FutureRun = Target.Larger (id {A = Bool})
    module Later = Future R layout (body repeat) (id {A = Bool})

    result-at = Target.result

    observed : ∀ n → result-at n ≡ P.observe (P.silent-probe n) D.step (initial swap)
    observed n = trans (sym (Target.commutes n))
      (cong (P.observe (P.silent-probe n) D.step)
        (trans (cong (λ x → D.decode (fst x) (snd x)) memory-law) initial-law))

    larger : ∀ n v → P.Agrees Later.Related (result-at n)
      (P.observe (P.silent-probe n) D.step (Later.add Target.before v))
    larger = FutureRun.allocate

  -- Both the returning and the unbounded runs are checked after coe.
  moved-result : Move.result-at false 8 ≡ after 7 (final swap)
  moved-result = trans (Move.observed false 8) (returns swap)

  moved-growth : ∀ n → Move.result-at true n ≡ P.delays n
  moved-growth n = trans (Move.observed true n) (Growing.diverges swap n)

  -- A previously absent diagonal becomes active. Compare with an
  -- independently evaluated and filled output, not just its returns.
  module Diagonal (repeat : Bool) where
    open Move repeat using (module M; module K)
    merge : Bool → Cartesian.Faces.Dim ⊤
    merge _ = var tt

    side = diagonal (var false) (var true)
    absent : ¬ Side side generic
    absent ()

    module Sub = K.Reindex merge bits-kan (sub-law merge)
    module Check {r} (b : Tube M.states r side) t where
      module Again = Sub.Again b generic t
      wall-law : Again.Out.again ≡ M.run (wall (box b (pull merge generic)) t refl)
      wall-law = trans (sym Again.Out.substitute)
        (on-wall (K.run-kan (K.boundary b)) (pull merge generic) t refl)
