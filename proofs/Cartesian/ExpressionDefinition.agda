{-# OPTIONS --safe --without-K --two-level #-}

-- Check the open body once. If the result is one of the instructions
-- implemented by CallDefinitions, derive that instruction and prove
-- that running it at any call agrees with unfolding the original tree.
module Cartesian.ExpressionDefinition where

open import Cartesian.ExpressionReplay hiding (module Query)
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? using
  (Binder; telescope; reverse-onto; module Over; module Extension) renaming (domain to binder-type)
open import Arithmetic.Natural using (+-zero; +-suc)
open import Agda.Builtin.Nat using () renaming (_-_ to _∸_)
import Cartesian.ExpressionCore as Core
open import Cartesian.ExpressionKernel using (Frame)
import Syntax as K
import Cartesian.ExpressionTrace as Trace
import Cartesian.ExpressionSubstitution as Sub
import Inference.Rule as R
import Inference.Conversion as C
import Inference.Decoration as D

private
  -- The declaration uses two groups of formal indices. In its open
  -- body all the variables are numbered in declaration order.
  expose : ℕ → Pattern → Code
  expose n (rigid c) = c
  expose n (meta i) = local i
  expose n (prior i) = local (n + i)
  expose n (l ∗ r) = expose n l ∙ expose n r

  -- The substitution uses actual, unnormalized argument occurrences.
  -- The default branch is unreachable for every referenced binder.
  raw-at : ℕ → Choice Tree → Tree
  raw-at i (hit t) = t
  raw-at i miss = C.embed (local i)

  replace : List Tree → ℕ → Tree
  replace ts (suc (suc (suc (suc (suc i))))) = raw-at i (lookup i (reverse-onto ts []))
  replace _ i = name i

  module Plug (ts : List Tree) = C.Substitute (replace ts) refl

  -- When a rigid head is present it must stay constant. All
  -- constructors in the supported signatures have this property.
  specialize : ℕ → Pattern → List Tree → Tree
  specialize n (rigid c) ts = C.embed c
  specialize n (meta i) ts = replace ts (5 + i)
  specialize n (prior i) ts = replace ts (5 + (n + i))
  specialize n (l ∗ r) ts = specialize n l ts · specialize n r ts

  earlier : ∀ (us xs : List Code) i {v} → lookup i us ≡ hit v → lookup i (us ++ xs) ≡ hit v
  earlier [] _ _ ()
  earlier (_ ∷ us) _ zero h = h
  earlier (_ ∷ us) xs (suc i) h = earlier us xs i h

  later : ∀ (us xs : List Code) i → lookup (length us + i) (us ++ xs) ≡ lookup i xs
  later [] xs i = refl
  later (_ ∷ us) xs i = later us xs i

  argument : ∀ (ts : List Tree) i {v} → C.select i (reverse-onto ts []) ≡ hit v →
    C.normal (replace ts (5 + i)) ≡ hit v
  argument ts i {v} h with C.pick i (reverse-onto ts []) h
  ... | x , pos , q = trans (cong (C.normal ∘ raw-at i) pos) (trans (C.sound q) (C.read-embed v))

  module Provided {ν c p t ts} (e : Entry ν c p t ts) (ds : D.Every {Entry ν} ts) where
    reversed : ∀ xs ys → D.Every {Entry ν} xs → D.Every {Entry ν} ys →
      D.Every {Entry ν} (reverse-onto xs ys)
    reversed [] ys _ ps = ps
    reversed (x ∷ xs) ys (q , qs) ps = reversed xs (x ∷ ys) qs (q , ps)

    at-index : ∀ i j xs → D.Every {Entry ν} xs →
      C.normal (raw-at i (lookup j xs)) ≡ hit (Sub.at-slot i (C.select j xs))
    at-index i _ [] _ = refl
    at-index i zero (x ∷ _) (h , _) with C.normal x | Trace.total {ν} x h
    ... | hit _ | _ = refl
    ... | miss | _ , ()
    at-index i (suc j) (_ ∷ xs) (_ , hs) = at-index i j xs hs

    total : ∀ i → C.normal (replace ts i) ≡ hit (Sub.names (Sub.actual c) i)
    total 0 = refl
    total 1 = refl
    total 2 = refl
    total 3 = refl
    total 4 = refl
    total (suc (suc (suc (suc (suc i))))) = trans
      (at-index i i (reverse-onto ts []) (reversed ts [] ds tt))
      (cong (hit ∘ Sub.at-slot i) (Entry.slots e i))

    open Plug.Total ts (Sub.names (Sub.actual c)) total public using (commutes)

-- Match the open variable at a forward index with the corresponding
-- de Bruijn index. The proof uses a complete telescope feed, so a
-- truncated offset can never pick the last binder by accident.
private
  mapped : ∀ {A B : Set} (f : A → B) i xs {a} → lookup i xs ≡ hit a →
    lookup i (map f xs) ≡ hit (f a)
  mapped f _ [] ()
  mapped f zero (_ ∷ _) e = cong (hit ∘ f) (inj e)
  mapped f (suc i) (_ ∷ xs) e = mapped f i xs e

  module Stack (ν : Types) where
    open Over ν

    pushed : ∀ {ρ τ} bs (d : Feed ρ bs τ) xs i →
      lookup (length bs + i) (stack bs d xs) ≡ lookup i xs
    pushed [] _ xs i = refl
    pushed (_ ∷ bs) (v , _ , d) xs i = trans
      (cong (λ j → lookup j (stack bs d (v ∷ xs))) (sym (+-suc (length bs) i)))
      (pushed bs d (v ∷ xs) (suc i))

    retain : ∀ {ρ τ} bs (d : Feed ρ bs τ) p {u} →
      Extension.read ρ p ≡ hit u → Extension.read τ p ≡ hit u
    retain [] d p h = trans (cong (λ r → Extension.read r p) (sym d)) h
    retain {ρ} (b ∷ bs) (v , _ , ds) p h = retain bs ds p (Extension.grow ρ b v p h)

    known-type : ∀ t → Witness t → Σ Code λ u → t ≡ hit u
    known-type (hit u) _ = u , refl

    -- Keep the binder and its instantiated domain together with the
    -- two orientations of the same value lookup.
    project : ∀ {ρ τ} bs (d : Feed ρ bs τ) (a : Binder → Code) xs i {u} →
      lookup i (map a bs) ≡ hit u →
      Σ Code λ v → (lookup i (arguments-of bs d) ≡ hit v) ×
        (lookup (length bs ∸ suc i) (stack bs d xs) ≡ hit v) ×
        Σ Binder λ b → (lookup i bs ≡ hit b) × Σ Code λ t →
          (Extension.read τ (binder-type b) ≡ hit t) × (ν v ≡ hit t)
    project [] d a xs i ()
    project {ρ} (b ∷ bs) (v , (w , e) , d) a xs zero _ =
      let t , h = known-type (ν v) w
      in v , refl , trans (cong (λ j → lookup j (stack bs d (v ∷ xs))) (sym (+-zero (length bs))))
        (pushed bs d (v ∷ xs) 0) , b , refl , t ,
        retain bs d (binder-type b) (Extension.grow ρ b v (binder-type b) (trans e h)) , h
    project (_ ∷ bs) (v , _ , d) a xs (suc i) h = project bs d a (v ∷ xs) i h

module Signature (f : Declaration) where
  n = length (implicit f)
  entries = telescope f
  context = map (expose n ∘ binder-type) entries
  target = expose n (result f)

  -- Rigid constructors are closed. Check this once for the result
  -- and all domains. Meta and prior positions specialize by lookup.
  Fixed : List Tree → Set
  Fixed ts =
    (Plug.act ts (C.embed target) , map (Plug.act ts ∘ C.embed) context) ≡
    (specialize n (result f) ts , map (λ b → specialize n (binder-type b) ts) entries)

  data Result : Code → Body → Set where
    takes : ∀ i → Result (local i) (use (length entries ∸ suc i))
    blank : Result (C.blank target) empty

  instruction : ∀ z → Choice (Σ Body (Result z))
  instruction (ref (suc (suc (suc (suc (suc i)))))) = hit (_ , takes i)
  instruction (ref 0 ∙ a) with codes a target
  ... | yes refl = hit (empty , blank)
  ... | no _ = miss
  instruction _ = miss

  module Site {ν c t ts b} (e : Entry ν c (program f b) t ts) where
    open Entry e renaming (slots to positions)
    open Over ν using (stack; assemble; source-order; output-type)
    private
      us = fst derivation
      xs = actuals args₀
      feed = assemble f args₀ want derivation
      count : length us ≡ n
      count = fst (snd (fst (snd derivation)))

      slot : ∀ i {v} → lookup i (us ++ xs) ≡ hit v → C.normal (replace ts (5 + i)) ≡ hit v
      slot i h = argument ts i (trans (positions i)
        (trans (cong (λ k → lookup i (inputs k ++ operands k)) (sym agrees)) h))

      together : ∀ u v {x y w} → (∀ {a} → u ≡ hit a → x ≡ hit a) →
        (∀ {a} → v ≡ hit a → y ≡ hit a) → u ⊛ v ≡ hit w → x ⊛ y ≡ hit w
      together miss _ _ _ ()
      together (hit _) miss _ _ ()
      together (hit _) (hit _) l r h = trans (cong₂ _⊛_ (l refl) (r refl)) h

    substituted : ∀ p {u} → inst us xs p ≡ hit u → C.normal (specialize n p ts) ≡ hit u
    substituted (rigid x) h = trans (C.read-embed x) h
    substituted (meta i) h = slot i (earlier us xs i h)
    substituted (prior i) h = slot (n + i)
      (trans (cong (λ j → lookup (j + i) (us ++ xs)) (sym count)) (trans (later us xs i) h))
    substituted (l ∗ r) h =
      together (inst us xs l) (inst us xs r) (substituted l) (substituted r) h

    result-specialized : C.normal (specialize n (result f) ts) ≡ hit (specialized c)
    result-specialized = substituted (result f)
      (trans (output-type f args₀ want derivation) (cong (hit ∘ specialized) agrees))

    -- Extend each binder judgement from the prefix to the full
    -- telescope. Every lookup now uses the same simultaneous map.
    module Instantiated (fixed : Fixed ts) (ds : D.Every {Entry ν} ts) where
      open Provided e ds public using (commutes)

      variable-at : ∀ i {u} → hit u ≡ lookup i context →
        (lookup i (inputs c ++ operands c) ≡ hit (Sub.actual c i)) ×
        (hit (Sub.act (Sub.actual c) u) ≡ ν (Sub.actual c i))
      variable-at i {u} h =
        let w , left , _ , b₀ , pos , v , read , typed =
              Stack.project ν entries feed (expose n ∘ binder-type) [] i (sym h)
            full = trans (cong (λ k → lookup i (inputs k ++ operands k)) (sym agrees))
              (trans (cong (lookup i) (sym (source-order (implicit f) (slots f) feed))) left)
            actual-w = cong (Sub.at-slot i) full
            plugged = inj (trans (sym (mapped (Plug.act ts ∘ C.embed) i context (sym h)))
              (trans (cong (lookup i ∘ snd) fixed)
                (mapped (λ a → specialize n (binder-type a) ts) i entries pos)))
            domain-eq = trans (sym (commutes (C.embed u) (C.read-embed u)))
              (trans (cong C.normal plugged) (substituted (binder-type b₀) read))
        in trans full (cong hit (sym actual-w)) ,
          trans domain-eq (trans (sym typed) (cong ν (sym actual-w)))

    -- Equality here is conversion of two raw terms. In particular,
    -- replacing a formal by a call does not replace it by a code.
    module AtBody (v : Checked (types context)) (instruction-ok : Result (value v) b)
        (rigid-fixed : Plug.act ts (C.embed target) ≡ specialize n (result f) ts) where
      private
        chosen : ∀ {z} → Result z b → types context z ≡ hit (ty v) →
          C.normal (Plug.act ts (C.embed z)) ≡ hit result-value
        chosen (takes i) h =
          let w , left , right , _ = Stack.project ν entries feed (expose n ∘ binder-type) [] i h
              eq = projected ν (length entries ∸ suc i) (stack entries feed [])
                     (In.Apply.output ν f args₀ want derivation) (trans (cong reduced agrees) readback)
          in slot i (trans (cong (lookup i) (sym (source-order (implicit f) (slots f) feed)))
            (trans left (trans (sym right) eq)))
        chosen blank h = trans
          (cong (hit type ⊛_) (trans (cong C.normal rigid-fixed) (trans result-specialized (sym result-type))))
          computes

      unfolded = Plug.act ts (raw v)
      evaluated : C.normal unfolded ≡ hit result-value
      evaluated = trans (C.sound (Plug.stable ts (reduces v))) (chosen instruction-ok (classified v))

      expands : C._≈_ (delta c (program f b) t ts) unfolded
      expands = C.Compare.complete {delta c (program f b) t ts} {unfolded} computes evaluated refl

-- A declaration in a checked module. The source of the instruction
-- is identified with the actual root of the observed open definition.
-- Both operations work at any occurrence, regardless of its caller.
Image = List Code × Report

-- Select the root in the independently read image. The equality
-- below transfers the source derivation to this concrete tree.
first-term : Report → Tree
first-term (returns-tree _ _ t) = t
first-term (proves _ t _ _ _) = t
first-term (comparison _ t _ _ _) = t

record Binding (report : Image) : Set where
  constructor binding
  field
    code : Program
    locals : List Code
    valid : Context.Typed [] locals
    implementation : Checked (types locals)
    parameters : locals ≡ fst report
    original : first-term (snd report) ≡ raw implementation
    instantiate : ∀ {Γ c t ts} (e : Entry (types Γ) c code t ts) → D.Every {Entry (types Γ)} ts →
      Sub.Instance locals Γ c implementation (Entry.result-value e)
    specializes : ∀ {ν c t ts} → Entry ν c code t ts →
      C._≈_ (Plug.act ts (D.form (annotation implementation))) t
    unfolds : ∀ {ν c t ts} → Entry ν c code t ts →
      C._≈_ (delta c code t ts) (Plug.act ts (raw implementation))

-- Only the source signature, result annotation and expression enter
-- the derivation. Neither a guessed instruction nor an observed normal
-- form is an input. The caller is checked under its own formal slots.
module Source (f : Declaration) (body-expr declared : Expr) where
  open Signature f
  module Query = Direct (canonical context) body-expr (annotated declared)
  success = Context.accept (R.check Query.run)

  module CheckedBody (valid : Witness (Context.accept (Context.check [] context)))
      (ok : Witness success) where
    locals-ok = Query.locals valid
    d = extract success ok
    term = snd (R.result Query.run d)

    -- All observations of this declaration agree with the very
    -- derivation used for compiling its callers.
    same-body : ∀ {o} → Query.Accepted o → (context , Query.read d) ≡ o
    same-body h = let d′ , eq = Conclusion.success h in
      trans (cong (λ r → context , Query.read r) (R.coherent Query.run d d′)) eq

    module Export (returns-type : ty term ≡ target)
        (fixed : ∀ ts → Fixed ts)
        (supported : Witness (instruction (value term))) where
      body = extract (instruction (value term)) supported
      compiled = program f (fst body)

      module AtCall {ν c t ts} (e : Entry ν c compiled t ts) where
        open Site.AtBody e term (snd body) (cong fst (fixed ts)) public
        type-after : C.normal (Plug.act ts (C.embed (ty term))) ≡ hit (specialized c)
        type-after = trans
          (cong (λ u → C.normal (Plug.act ts (C.embed u))) returns-type)
          (trans (cong C.normal (cong fst (fixed ts))) (Site.result-specialized e))

        -- The substituted open result type converts to the precise
        -- unreduced classifier at this occurrence.
        type-conversion : C._≈_ (Plug.act ts (D.form (annotation term))) t
        type-conversion = C.chain (Plug.stable ts (C.reduces (D.form (annotation term)) (D.reads (annotation term))))
          (C.Compare.complete {Plug.act ts (C.embed (ty term))} {t} type-after (Entry.result-type e) refl)

      -- The derivation of a successful invocation supplies a typed
      -- substitution for the entire open body, not just its result.
      instantiate : ∀ {Γ c t ts} (e : Entry (types Γ) c compiled t ts) → D.Every {Entry (types Γ)} ts →
        Sub.Instance context Γ c term (Entry.result-value e)
      instantiate {Γ} {ts = ts} e ds =
        let module Args = Site.Instantiated e (fixed ts) ds
            module App = AtCall e
            ty-eq = inj (trans (sym (Args.commutes (C.embed (ty term)) (C.read-embed (ty term)))) App.type-after)
            val-eq = inj (trans (sym (Args.commutes (raw term) (normalizes term))) App.evaluated)
        in Sub.instance-of (λ i h → snd (Args.variable-at i h))
          (λ i h → fst (Args.variable-at i h)) ty-eq val-eq

      publish : ∀ {o} → Query.Accepted o → Binding o
      publish {o} h = binding compiled context locals-ok term (cong fst (same-body h))
        (cong (first-term ∘ snd) (sym (same-body h)))
        instantiate AtCall.type-conversion AtCall.expands

-- Keys are positions in a particular module. Two functions that
-- implement the same projection can have different open bodies.
Library = ℕ → Choice (Σ Image Binding)

address : Tree → Choice ℕ
address (delta c _ _ _) = hit (callee c)
address _ = miss

actual : Tree → Choice Program
actual (delta _ p _ _) = hit p
actual _ = miss

module Link (lib : Library) where
  private
    program-of : Choice (Σ Image Binding) → Choice Program
    program-of miss = miss
    program-of (hit (_ , d)) = hit (Binding.code d)

  declared : Choice ℕ → Choice Program
  declared (hit k) = program-of (lib k)
  declared miss = miss

  expected = declared ∘ address

  record Expansion {Γ : List Code} (c : Call) (p : Program) (t : Tree) (ts : List Tree) : Set where
    constructor expansion
    field
      report : Image
      owner : Binding report
      resolves : lib (callee c) ≡ hit (report , owner)
      matches : p ≡ Binding.code owner

    open Binding owner public using (implementation; valid; original; parameters)

    invocation = delta c p t ts
    unfolded = Plug.act ts (raw implementation)
    field
      specializes : C._≈_ (Plug.act ts (D.form (annotation implementation))) t
      computes : C._≈_ invocation unfolded
      checked-tree : All (types Γ) invocation
      substitution : Sub.Instance (Binding.locals owner) Γ c implementation
        (Entry.result-value (fst checked-tree))

    module Kernel {g} {Ω : K.Ctx g} (f : Frame Γ Ω)
        ⦃ site : Core.Layout invocation ⦄ ⦃ body : Core.Layout (first-term (snd report)) ⦄ =
      Sub.Unfold valid checked-tree substitution original f ⦃ site ⦄ ⦃ body ⦄

  Resolution : List Code → Tree → Set
  Resolution Γ (delta c p t ts) = Expansion {Γ} c p t ts
  Resolution Γ _ = ⊤

  private
    expand : ∀ {Γ c p t ts} (ds : All (types Γ) (delta c p t ts)) d →
      lib (callee c) ≡ d → hit p ≡ program-of d → Expansion {Γ} c p t ts
    expand ds miss h ()
    expand {Γ} ds (hit (o , d)) h q with inj q
    ... | refl = let e = fst ds in expansion o d h refl (Binding.specializes d e)
      (Binding.unfolds d e) ds (Binding.instantiate d {Γ} e (snd (snd ds)))

  interpret : ∀ {Γ} t → All (types Γ) t → actual t ≡ expected t → Resolution Γ t
  interpret (name _) _ _ = tt
  interpret (_ · _) _ _ = tt
  interpret {Γ} (delta c p t ts) ds h = expand {Γ} {c} {p} {t} {ts} ds _ refl h

  -- A library slot is checked against the declaration at its original
  -- module position, even if another declaration has the same program.
  -- Every occurrence resolving to this key unfolds that very body.
  module Declared (k : ℕ) {o} (d : Binding o) (at-key : lib k ≡ hit (o , d)) where
    private
      body : Σ Image Binding → Tree
      body x = raw (Binding.implementation (snd x))

    at-declaration : ∀ {Γ c p t ts} (e : Expansion {Γ} c p t ts) → callee c ≡ k →
      raw (Expansion.implementation e) ≡ raw (Binding.implementation d)
    at-declaration e h = cong body (inj (trans (sym (Expansion.resolves e)) (trans (cong lib h) at-key)))
