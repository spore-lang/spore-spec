{-# OPTIONS --safe --without-K #-}

-- A call through an input saved at lambda introduction descends to
-- an older value even when the argument grows. The callee and the
-- argument keep their own types, computations and flow positions.
open import Foundation
open import Data.Dickson using (Fin; first; more)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table; Matrix; graph; cell; end-row; position)

module Inference.Program.Capture {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m) where

open Language (Fin m)
open import Evidence.Decision using (nat?; Witness; extract)
open import Arithmetic.Natural using (suc-inj)
open import Data.WellFounded using (WF; Acc)
open import Inference.Program.Patterns using (Context; Origin; free; parameters)
open import Inference.Program.Typing D direct
open import Inference.Program.Machine D using (run; apply; _▷_; Runs; complete; unique)
open import Inference.Program.Telescope D using (Prefix; supply; load)
open import Inference.Program.Rank D using
  (Axes; Envs; Computes; Related; yield; Below; callee; step′; saved; callee-accessible; module Size; module Calls)
open Calls direct using (Call)
open import Inference.Program.Decision D direct using (module Checked)
import Inference.Program.Conversion D as Conversion
import Inference.Unfolding as U
import Inference.Program.Substitution D as Sub

private
  variable
    Ξ Γ : Context
    j : ℕ
    f : Value

  after : ∀ σ i ρ → at i ρ ≡ hit f → at i (Sub.env σ ρ) ≡ hit (Sub.val σ f)
  after _ _ [] ()
  after σ zero (_ ∷ _) refl = refl
  after σ (suc i) (_ ∷ ρ) e = after σ i ρ e

-- Ξ is the original parameter telescope. A lambda captures the entire
-- current scope, but never its own argument or later pattern bindings.
data Place (Ξ : Context) : Context → Set where
  named : ∀ ps → Place Ξ (ps ++ Ξ)
  inside : Term → ∀ ps qs → Place Ξ (qs ++ (ps ++ Ξ))

private
  add : ∀ p → Place Ξ Γ → Place Ξ (p ∷ Γ)
  add p (named ps) = named (p ∷ ps)
  add p (inside b ps qs) = inside b ps (p ∷ qs)

  extend : ∀ Δ → Place Ξ Γ → Place Ξ (Δ ++ Γ)
  extend [] s = s
  extend (p ∷ Δ) s = add p (extend Δ s)

  enter : ∀ a b → Place Ξ Γ → Place Ξ ((a , free) ∷ Γ)
  enter a b (named ps) = inside b ps ((a , free) ∷ [])
  enter {Ξ} a b (inside _ ps qs) =
    subst (λ Γ → Place Ξ ((a , free) ∷ Γ)) (++-assoc qs ps Ξ)
      (inside b (qs ++ ps) ((a , free) ∷ []))

  skip : Context → ℕ → Choice ℕ
  skip [] i = hit i
  skip (_ ∷ _) zero = miss
  skip (_ ∷ ps) (suc i) = skip ps i

  offset : ∀ {A : Set} ps i → skip ps i ≡ hit j → ∀ (xs ys : List A) →
    length xs ≡ length ps → at i (xs ++ ys) ≡ at j ys
  offset [] i refl [] ys _ = refl
  offset [] i refl (_ ∷ _) ys ()
  offset (_ ∷ _) zero () _ _ _
  offset (_ ∷ ps) (suc i) eq [] ys ()
  offset (_ ∷ ps) (suc i) eq (_ ∷ xs) ys p =
    offset ps i eq xs ys (suc-inj p)

record Site (Ξ : Context) : Set where
  constructor call
  field
    {locals} : Context
    {owner} : Owner
    {a b} : Ty
    {g} : Origin
    place : Place Ξ locals
    index : ℕ
    argument : Term
    found : at index locals ≡ hit ((a ⇒ b) , g)
    argument-ok : Has owner locals argument a

  application = app (var index) argument

  typing : Has owner locals application b
  typing = apply′ (local found) argument-ok

slot : Site Ξ → Choice ℕ
slot (call (named _) _ _ _ _) = miss
slot (call (inside _ ps qs) i _ _ _) = then-match (skip qs i) (skip ps)

-- Traverse the same derivation as the fundamental theorem. A failed
-- guard restores the original scope. A successful one adds its prefix.
mutual
  sites : ∀ {s t a} → Place Ξ Γ → Has s Γ t a → List (Site Ξ)
  sites _ (local _) = []
  sites _ num = []
  sites _ bit′ = []
  sites _ single = []
  sites _ empty-list = []
  sites p (tuple′ h k) = sites p h ++ sites p k
  sites p (item′ h k) = sites p h ++ sites p k
  sites p (left′ h) = sites p h
  sites p (right′ h) = sites p h
  sites p (leaf′ h) = sites p h
  sites p (fork′ h) = sites p h
  sites p (abstract′ {a = a} {t = b} h) = sites (enter a b p) h
  sites p (apply′ {y = x} (local {i = i} e) h) = call p i x e h ∷ sites p h
  sites p (apply′ h k) = sites p h ++ sites p k
  sites p (bind′ h k) = sites p h ++ sites (add _ p) k
  sites _ (acquire _ _) = []
  sites p (invoke′ hs _) = actuals p hs
  sites p (match′ h bs _) = sites p h ++ branches p bs

  actuals : ∀ {s ts as} → Place Ξ Γ → Arguments s Γ ts as → List (Site Ξ)
  actuals p none′ = []
  actuals p (arg′ h hs) = sites p h ++ actuals p hs

  branches : ∀ {s a g b d bs ms} → Place Ξ Γ → Branches s Γ a g b d bs ms → List (Site Ξ)
  branches p finish = []
  branches p (plain {Δ = Δ} _ h bs) = sites (extend Δ p) h ++ branches p bs
  branches p (guarded {Δ = Δ} _ h bs) = conditions (extend Δ p) h ++ branches p bs

  conditions : ∀ {s gs t b} → Place Ξ Γ → Conditions s Γ gs t b → List (Site Ξ)
  conditions p (body′ h) = sites p h
  conditions p (test′ {Δ = Δ} h _ hs) = sites p h ++ conditions (extend Δ p) hs

-- For every input telescope of the right length, recover the actual
-- callback. Read its slot again after simultaneous substitution.
-- Only the old environment contributes to the enclosing closure.
private
  present : ∀ {p : Ty × Origin} i Γ → at i Γ ≡ hit p →
    ∀ (ρ : Env) → length ρ ≡ length Γ → Σ Value λ f → at i ρ ≡ hit f
  present _ [] () _ _
  present _ (_ ∷ _) _ [] ()
  present zero (_ ∷ _) _ (x ∷ _) _ = x , refl
  present (suc i) (_ ∷ Γ) eq (_ ∷ ρ) h = present i Γ eq ρ (suc-inj h)

  reaches : ∀ (b : Term) ρ i x ξ f → Set
  reaches b ρ i x ξ f = ∀ σ →
    Acc Below (callee (Sub.val σ f)) ×
    Size.Holds strong (callee (Sub.val σ (closure b ρ))) (callee (Sub.val σ f)) ×
    (∀ {v} → Runs (run x (Sub.env σ ξ)) v →
      Prefix (run (app (var i) x) (Sub.env σ ξ)) (apply (Sub.val σ f) v))

  invokes : ∀ b ρ i x ξ k → at k ρ ≡ hit f → at i ξ ≡ at k ρ → reaches b ρ i x ξ f
  invokes b ρ i x ξ k p q σ =
    callee-accessible _ , step′ (saved {i = k} (after σ k ρ p)) ,
    supply (load {i} (after σ i ξ (trans q p)))

Sound : Site Ξ → ℕ → Set
Sound (call (named _) _ _ _ _) _ = ⊥
Sound {Ξ} (call {a = a} {b} {g} (inside t ps qs) i x _ _) j =
  (at j Ξ ≡ hit ((a ⇒ b) , g)) ×
  (∀ (old new args : Env) → length old ≡ length ps → length new ≡ length qs →
    length args ≡ length Ξ → Σ Value λ f →
    (at j args ≡ hit f) × reaches t (old ++ args) i x (new ++ (old ++ args)) f)

verify : ∀ (s : Site Ξ) j → slot s ≡ hit j → Sound s j
verify (call (named _) _ _ _ _) _ ()
verify {Ξ} (call (inside t ps qs) i x e _) j h with skip qs i in pre | h
... | miss | ()
... | hit k | eq = param , λ old new args p q r →
  let f , at-j = present j Ξ param args r
  in f , at-j , invokes t (old ++ args) i x (new ++ (old ++ args)) k
    (trans (offset ps k eq old args p) at-j) (offset qs i pre new (old ++ args) q)
  where
  param = trans (sym (trans (offset qs i pre qs (ps ++ Ξ) refl) (offset ps k eq ps Ξ refl))) e

-- The source justifying a closure edge depends on the language of
-- the lambda. The edge table and the size-change check do not.
module Component {w : ℕ} (OriginOf : Matrix w → Set) where
  record Edge : Set where
    constructor edge
    field
      observed : Matrix w
      origin : OriginOf observed
      others : List (OriginOf observed)

    sources = origin ∷ others

  module Order {n} (edges : Fin n → Fin n → List Edge) where
    table = graph w (λ i j → map Edge.observed (edges i j))
    open Calls table public using (terminate) renaming (Call to Link)

    well-founded : Witness terminate → WF Link
    well-founded = extract terminate

module Analysis (defs : Definitions) where
  inputs = λ f → parameters id (domains (D f)) []

  calls : ∀ f → List (Site (inputs f))
  calls f = sites (named []) (defs f)

  report : Fin m → List (Choice ℕ)
  report f = map slot (calls f)

  -- Descent remains meaningful in a rejected group. Semantic
  -- preservation additionally requires the group's termination proof.
  record Verified {Ξ : Context} (xs : List (Site Ξ)) (i j : ℕ) : Set where
    constructor located
    field
      site : Site Ξ
      selected : at i xs ≡ hit site
      descent : Sound site j
    open Site site

    module Total (wf : WF Call) where
      module C = Checked defs wf

      meaning : ∀ {n ρ ξ} → Envs n locals ρ ξ → Computes b (run application ρ) (run application ξ)
      meaning = C.evaluate typing

      -- Supply both argument runs needed by descent. The source values
      -- are fixed before choosing a substitution or a new continuation.
      operands : ∀ {n ρ ξ} → Envs n locals ρ ξ →
        Σ Value λ u → Σ Value λ v → Related a u v ×
        (∀ σ → Runs (run argument (Sub.env σ ρ)) (Sub.val σ u) ×
               Runs (run argument (Sub.env σ ξ)) (Sub.val σ v))
      operands e with C.evaluate argument-ok e
      ... | yield u v p q h = u , v , h , λ σ → Sub.replay σ (complete p) , Sub.replay σ (complete q)

      contextual : ∀ {n ρ ξ} → Ground b → Envs n locals ρ ξ → ∀ σ k →
        Conversion.Def.Converts (U.call (run application (Sub.env σ ρ) ▷ k))
                                (U.call (run application (Sub.env σ ξ) ▷ k))
      contextual ground env σ k = Conversion.within σ k (C.related-inputs typing ground env)

      later : ∀ {n ρ ξ} → Ground b → Envs n locals ρ ξ → ∀ σ →
        Conversion.Def.Converts (U.call (run application (Sub.env σ ρ) ▷ []))
                                (U.call (run application (Sub.env σ ξ) ▷ []))
      later ground env σ = contextual ground env σ []

  private
    recover : ∀ (xs : List (Site Ξ)) i j → at i (map slot xs) ≡ hit (hit j) → Verified xs i j
    recover [] _ _ ()
    recover (s ∷ _) zero j eq = located s refl (verify s j (unbox eq))
      where
      unbox : ∀ {a b : Choice ℕ} → hit a ≡ hit b → a ≡ b
      unbox refl = refl
    recover (_ ∷ xs) (suc i) j eq with recover xs i j eq
    ... | located s p q = located s p q

  certify : ∀ (observed : Fin m → List (Choice ℕ)) → (∀ f → report f ≡ observed f) →
    ∀ f i j → at i (observed f) ≡ hit (hit j) →
    Verified (calls f) i j
  certify observed eq f i j h = recover (calls f) i j (trans (cong (at i) (eq f)) h)

  -- A solved component of unary closures can have several entries for
  -- the same pair of functions. Check each matrix against its own site.
  -- The argument is last in the local prefix. Later pattern and let
  -- bindings precede it in the de Bruijn environment.
  private
    data Input (k : ℕ) : Term → Grade → Set where
      same : Input k (var k) weak
      any-input : ∀ {t} → Input k t unknown

    classify : ∀ t k → Σ Grade (Input k t)
    classify (var i) k with nat? i k
    ... | yes refl = weak , same
    ... | no _ = unknown , any-input
    classify _ _ = unknown , any-input

    argument : ∀ {t k g} → Input k t g → ∀ {x y} ρ σ →
      at k ρ ≡ hit x → Runs (run t (Sub.env σ ρ)) y →
      Size.Holds g (callee (Sub.val σ x)) (callee y)
    argument {k = k} same ρ σ p q = cong callee
      (unique (complete (load {k} (after σ k ρ p))) (complete q))
    argument any-input _ _ _ _ = tt

    last : ∀ k (ρ ξ : Env) → length ρ ≡ suc k → Σ Value λ v → at k (ρ ++ ξ) ≡ hit v
    last _ [] _ ()
    last zero (x ∷ _) _ _ = x , refl
    last (suc k) (_ ∷ ρ) ξ q = last k ρ ξ (suc-inj q)

    diagonal : Grade → Matrix 2
    diagonal g = cell (cell g (cell unknown end-row)) (cell (cell unknown (cell strong end-row)) end-row)

    expected : Site Ξ → Choice (Matrix 2)
    expected (call (inside _ _ (_ ∷ qs)) _ t _ _) = hit (diagonal (fst (classify t (length qs))))
    expected _ = miss

  -- Several applications can contribute the same matrix. Keep
  -- the matrix once and check it against every candidate site.
  record Source (observed : Matrix 2) : Set where
    constructor source
    field
      owner : Fin m
      {site-index parameter} : ℕ
      checked : Verified (calls owner) site-index parameter
      agrees : hit observed ≡ expected (Verified.site checked)

  open Component Source public using (Edge; edge; module Edge)

  module Cycle {n} (edges : Fin n → Fin n → List Edge) where
    open Component.Order Source edges public
    -- Both slots contain finite values. The first only tests equality,
    -- the second is ordered by descent through a closure environment.
    point : Value → Value → Axes
    point x f zero = callee x
    point x f (suc _) = callee f

    private
      ready : ∀ x f i → Acc Below (point x f i)
      ready x f zero = callee-accessible x
      ready x f (suc _) = callee-accessible f

      listed : ∀ {e es} → At e es → At (Edge.observed e) (map Edge.observed es)
      listed here = here
      listed (there p) = there (listed p)

    Fires : Fin n → Fin n → Site Ξ → ℕ → Set
    Fires r s (call (named _) _ _ _ _) _ = ⊥
    Fires r s (call (inside _ _ []) _ _ _ _) _ = ⊥
    Fires {Ξ} r s (call (inside t ps (_ ∷ qs)) i u _ _) j =
      ∀ old new args → length old ≡ length ps → length new ≡ suc (length qs) → length args ≡ length Ξ →
      let ρ = old ++ args
          ξ = new ++ ρ
      in Σ Value λ f → Σ Value λ x → (at j args ≡ hit f) × (at (length qs) ξ ≡ hit x) ×
        (∀ σ {y} → Runs (run u (Sub.env σ ξ)) y →
          Link (s , point y (Sub.val σ f)) (r , point (Sub.val σ x) (Sub.val σ (closure t ρ))) ×
          Prefix (run (app (var i) u) (Sub.env σ ξ)) (apply (Sub.val σ f) y))

    private
      fire : ∀ {r s A} (a : Site Ξ) j → At A (Table.direct table r s) →
        hit A ≡ expected a → Sound a j → Fires r s a j
      fire (call (named _) _ _ _ _) _ _ ()
      fire (call (inside _ _ []) _ _ _ _) _ _ ()
      fire (call (inside t ps (_ ∷ qs)) i u _ _) j member refl h old new args p q d
        with snd h old new args p q d | last (length qs) new (old ++ args) q
      ... | f , saved-at , go | x , input-at = f , x , saved-at , input-at , λ σ {y} z →
        (_ , member , (λ b → ready y (Sub.val σ f) (position b)) , (λ where
          first first → argument (snd (classify u (length qs))) (new ++ (old ++ args)) σ input-at z
          first (more first) → tt
          (more first) first → tt
          (more first) (more first) → fst (snd (go σ)))) , snd (snd (go σ)) z

    applies : ∀ {r s e} → At e (edges r s) → ∀ {c} → At c (Edge.sources e) →
      Fires r s (Verified.site (Source.checked c)) (Source.parameter c)
    applies p {c} _ = fire _ _ (listed p) (Source.agrees c) (Verified.descent (Source.checked c))
