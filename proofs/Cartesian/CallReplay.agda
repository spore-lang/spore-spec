{-# OPTIONS --safe --without-K --two-level #-}

-- Readback protocol. Inputs are taken from the parsed declaration,
-- caller context and unelaborated call. Observations contain only
-- data from the checked term. Neither supplies a typing derivation.
module Cartesian.CallReplay where

open import Foundation public
open import Evidence.Decision using (nat?)
open import Cartesian.Decision using (and?; or?)
open import Cartesian.CallClauses nat? public hiding (nat?)
open import Inference.Telescope nat? public using (Body; empty; use; Program; program; signature; returns)
open import Inference.Telescope nat? using (telescope; module Over)
open import Cartesian.Faces public using (Face; at; const; meet; join; var; bound; _+ᵈ_)
open import Cartesian.Cover ℕ nat? using (Clause)
open import Cartesian.Guard using (tests; arrange)
open import Agda.Primitive using (SSetω)
open import Kernel.Elaboration nat? using (module InContext)
open import Cartesian.CallKernel nat? using (module ForCall)
open import Inference.Conversion using (blank)
open import Inference.Conversion public using
  (Call; invoke; callee; inputs; operands; domains; specialized; reduced)
import Syntax as K
import Model as M

-- Disjoint names for builtins and caller locals. Universe levels have
-- already been fixed to the small universe by this fragment.
type int bool list id-type : Code
type = ref 0
int = ref 1
bool = ref 2
list = ref 3
id-type = ref 4

local : ℕ → Code
local i = ref (5 + i)

-- Caller annotations are in binder order. A type argument can itself
-- be a list type. No equalities of the interpreted carriers are tested.
data Origin : Code → Set where
  small : ∀ {v} → Origin v
  bound-at : (i : ℕ) → Origin (local i)
  unknown : ∀ {v} → Origin v

classifier : ∀ {v} → List Code → Origin v → Choice Code
classifier Γ small = hit type
classifier Γ (bound-at i) = lookup i Γ
classifier Γ unknown = miss

origin : List Code → ∀ v → Origin v
origin Γ (ref 1) = small
origin Γ (ref 2) = small
origin Γ (ref (suc (suc (suc (suc (suc i)))))) = bound-at i
origin Γ (ref 3 ∙ a) with classifier Γ (origin Γ a)
... | hit (ref 0) = small
... | _ = unknown
origin Γ _ = unknown

infer : List Code → Code → Choice Code
infer Γ v = classifier Γ (origin Γ v)

Types = Code → Choice Code

IsValue : Types → Code → Code → Set
IsValue ν u x = (hit type ≡ ν u) × (hit u ≡ ν x)

IsProof : Types → Code → Code → Code → Code → Set
IsProof ν u x y q = hit (id-type ∙ u ∙ x ∙ y) ≡ ν q

isValue? : ∀ ν u x → Dec (IsValue ν u x)
isValue? ν u x = and? (choice codes (hit type) (ν u)) (choice codes (hit u) (ν x))

Slot = IsValue ∘ infer
About = IsProof ∘ infer
slot? : ∀ Γ u x → Dec (Slot Γ u x)
slot? Γ = isValue? (infer Γ)

-- Project each part separately so Cubical Agda need not invert
-- constructor paths by indexed pattern matching.
parts : Code → Code × Code × Code
parts (a ∙ u ∙ x ∙ y) = u , x , y
parts t = t , t , t

-- Check the caller in source order, before splitting it into groups
-- of independent value and proof slots. In particular a forward
-- reference does not become valid by looking in the final context.
module Context where
  private
    endpoints : List Code → Code → Code → Code → Code → Set
    endpoints Γ t u x y = (t ≡ id-type ∙ u ∙ x ∙ y) × Slot Γ u x × Slot Γ u y

  Form : List Code → Code → Set
  Form Γ t = let u , x , y = parts t in
    (t ≡ type) ⊎ (hit type ≡ infer Γ t) ⊎ endpoints Γ t u x y

  form? : ∀ Γ t → Dec (Form Γ t)
  form? Γ t = let u , x , y = parts t in
    or? (codes t type) (or? (choice codes (hit type) (infer Γ t))
      (and? (codes t (id-type ∙ u ∙ x ∙ y)) (and? (slot? Γ u x) (slot? Γ u y))))

  Typed : List Code → List Code → Set
  Typed Γ [] = ⊤
  Typed Γ (t ∷ ts) = Form Γ t × Typed (Γ ++ t ∷ []) ts

  check : ∀ Γ ts → Dec (Typed Γ ts)
  check Γ [] = yes tt
  check Γ (t ∷ ts) = and? (form? Γ t) (check (Γ ++ t ∷ []) ts)

  -- A local classified in a prefix still has that classifier in
  -- the complete context. We need this when an Id proof is passed
  -- through a generic argument and becomes a value of a small type.
  private
    later : ∀ (δ ts : List Code) i {t} → hit t ≡ lookup i δ → hit t ≡ lookup i (δ ++ ts)
    later [] _ _ ()
    later (_ ∷ _) _ zero h = h
    later (_ ∷ δ) ts (suc i) h = later δ ts i h

    weaken : ∀ δ ts x {t} → hit t ≡ infer δ x → hit t ≡ infer (δ ++ ts) x
    weaken δ ts (ref 0) ()
    weaken δ ts (ref 1) h = h
    weaken δ ts (ref 2) h = h
    weaken δ ts (ref 3) ()
    weaken δ ts (ref 4) ()
    weaken δ ts (ref (suc (suc (suc (suc (suc i)))))) h = later δ ts i h
    weaken δ ts (ref 3 ∙ x) h with infer δ x in p | h
    ... | hit (ref 0) | e rewrite sym (weaken δ ts x (sym p)) = e
    ... | hit (ref (suc _)) | ()
    ... | hit (_ ∙ _) | ()
    ... | miss | ()
    weaken δ ts (ref 0 ∙ _) ()
    weaken δ ts (ref 1 ∙ _) ()
    weaken δ ts (ref 2 ∙ _) ()
    weaken δ ts (ref (suc (suc (suc (suc _)))) ∙ _) ()
    weaken δ ts ((_ ∙ _) ∙ _) ()

    grow : ∀ δ ts t → Form δ t → Form (δ ++ ts) t
    grow δ ts t (inl p) = inl p
    grow δ ts t (inr (inl p)) = inr (inl (weaken δ ts t p))
    grow δ ts t (inr (inr (e , (a , b) , (c , d)))) =
      let u , x , y = parts t in inr (inr (e ,
        (weaken δ ts u a , weaken δ ts x b) , (weaken δ ts u c , weaken δ ts y d)))

    stored : ∀ δ ts → Typed δ ts → ∀ i {t} → hit t ≡ lookup i ts → Form (δ ++ ts) t
    stored δ [] _ _ ()
    stored δ ts@(u ∷ _) (h , _) zero e = subst (Form (δ ++ ts)) (sym (inj e)) (grow δ ts u h)
    stored δ (u ∷ ts) (_ , hs) (suc i) {t} e =
      subst (λ Γ → Form Γ t) (++-assoc δ (u ∷ []) ts) (stored (δ ++ u ∷ []) ts hs i e)

  classifier-at : ∀ Γ → Typed [] Γ → ∀ i {t} → hit t ≡ lookup i Γ → Form Γ t
  classifier-at Γ = stored [] Γ

  accept : ∀ {A : Set} → Dec A → Choice A
  accept (yes p) = hit p
  accept (no _) = miss

  admit : ∀ Γ → Witness (accept (check [] Γ)) → Typed [] Γ
  admit Γ = extract (accept (check [] Γ))

-- Read only transparent bodies in the observer. A projection uses the
-- actual substitution, even when its binder was absent from the source
-- call. Empty list constructors retain their element type in core.
Value = Code

nil named : Code → Value
nil u = blank (list ∙ u)
named = id

private
  named-at : Code → Code → Choice Code → Choice Value
  named-at t v miss = miss
  named-at t v (hit u) with codes u t
  ... | yes _ = hit (named v)
  ... | no _ = miss

unfold : Types → Body → List Code → Code → Choice Value
unfold ν empty xs (ref 3 ∙ t) = hit (nil t)
unfold ν empty xs _ = miss
unfold ν (use i) xs t = then-match (lookup i xs) λ v → named-at t v (ν v)

unfold-variable : ∀ ν i xs t v → lookup i xs ≡ hit v → hit t ≡ ν v →
  unfold ν (use i) xs t ≡ hit (named v)
unfold-variable ν i xs t v pos ty =
  trans (cong (λ a → then-match a (λ x → named-at t x (ν x))) pos)
    (trans (cong (named-at t v) (sym ty)) same)
  where
    same : named-at t v (hit t) ≡ hit (named v)
    same with codes t t
    ... | yes _ = refl
    ... | no bad = abort (bad refl)

-- Invert the transparent instruction without inspecting a proof
-- of an equality in the interpreted carrier.
projected : ∀ ν i xs t {v} → unfold ν (use i) xs t ≡ hit v → lookup i xs ≡ hit v
projected ν i xs t e with lookup i xs
... | miss = e
... | hit x with ν x
...   | miss = abort (bad e)
  where
    bad : ∀ {x : Code} → miss ≡ hit x → ⊥
    bad ()
...   | hit u with codes u t
...     | yes _ = e
...     | no _ = abort (bad e)
  where
    bad : ∀ {x : Code} → miss ≡ hit x → ⊥
    bad ()

data Observation : Set where
  assertion : Call → Code → Code → Observation
  returned : Call → Code → Observation
  boundary : ℕ → Code → Code → List (Clause × Call) → Observation

-- A successful replay gives the derivation itself. A negative result
-- rules out *all* derivations for this query, including alternate
-- implicit solutions. The observation is never an input to the search.
module Inspect {D O : Set} (Γ : List Code) (read : D → O) (test : Dec D) where
  private
    observe : Dec D → Choice (List Code × O)
    observe (yes d) = hit (Γ , read d)
    observe (no _) = miss

    capture : ∀ r {t} → observe r ≡ hit t → Σ D λ d → (Γ , read d) ≡ t
    capture (yes d) p = d , inj p
    capture (no _) ()

    reject : ∀ r → observe r ≡ miss → ¬ D
    reject (yes _) ()
    reject (no bad) _ = bad

  locals = Context.admit Γ
  replay = observe test
  verified = capture test
  impossible = reject test

module Read (ν : Types) (key : ℕ) (src : Program) (a : Arguments) where
  private f = signature src
  module A = In.Apply ν f a
  open Over ν using (assemble; stack) renaming (domains to classifiers)

  call : ∀ want → A.Derivation want → Call
  call want d = invoke key (fst d) (actuals a)
    (classifiers (telescope f) feed) t (unfold ν (returns src) (stack (telescope f) feed []) t)
    where
      feed = assemble f a want d
      t = A.output want d

-- A realization is attached to the declaration and caller context,
-- independently of any call, expected type, guard or observation.
record Implementation (ν : Types) (src : Program) : SSetω where
  constructor realize
  field
    {g} : Level
    {Δ} : K.Ctx g
    {level} : Level
    {A} : K.Ty Δ level
    {body} : K.Tm Δ A
    decode : Code → M.Env Δ → Set
    schema : InContext.Implements ν decode src K.ident body

Solved : Types → Program → Arguments → Set
Solved ν src a = Σ (Choice Code) (In.Apply.Derivation ν (signature src) a)

module Applied {ν src} (r : Implementation ν src) (a : Arguments) (s : Solved ν src a) where
  open Implementation r
  open InContext ν decode using (module Given; module Compiled)
  open Compiled (Given.synth src schema a (fst s) (snd s)) public
    using (term; target; reduced; reduces; preserves; reflexivity)

module Query (Γ : List Code) = Read (infer Γ)
Realization : List Code → Program → SSetω
Realization Γ = Implementation (infer Γ)
Solution = Solved ∘ infer

module Application {Γ : List Code} {src} (r : Realization Γ src) (a : Arguments) (s : Solution Γ src a) =
  Applied r a s

calls : Observation → List Call
calls (returned c _) = c ∷ []
calls (assertion c _ _) = c ∷ []
calls (boundary _ _ _ rows) = map snd rows

reported : ∀ Γ key src a → Solution Γ src a → Call
reported Γ key src a (want , d) = Query.call Γ key src a want d

private
  at-index : ∀ {X Y : Set} (f : X → Y) i xs {y} → lookup i (map f xs) ≡ hit y →
    Σ X λ x → (lookup i xs ≡ hit x) × (f x ≡ y)
  at-index f _ [] ()
  at-index f zero (x ∷ _) e = x , refl , inj e
  at-index f (suc i) (_ ∷ xs) e = at-index f i xs e

-- The entire sequence of observations comes from the derivations
-- extracted by verified. This includes the empty sequence and repeated
-- live clauses, in the order in which the source was checked.
record Trace (Γ : List Code) (key : ℕ) (src : Program) (a : Arguments) (o : Observation) : Set where
  constructor trace
  field
    valid : Context.Typed [] Γ
    steps : List (Solution Γ src a)
    aligned : map (reported Γ key src a) steps ≡ calls o

  -- Index into the observed sequence. Equal calls at different
  -- positions still recover their own source derivations.
  recover : ∀ i {c} → lookup i (calls o) ≡ hit c →
    Σ (Solution Γ src a) λ s → (lookup i steps ≡ hit s) × (reported Γ key src a s ≡ c)
  recover i e = at-index (reported Γ key src a) i steps (trans (cong (lookup i) aligned) e)

module Direct (Γ : List Code) (key : ℕ) (src : Program) (a : Arguments) (want : Choice Code) where
  open In.Apply (infer Γ) (signature src) a want public

  read : Derivation → Observation
  read d = returned (Query.call Γ key src a want d) (output d)

  open Inspect Γ read check public

  module Kernel ⦃ r : Realization Γ src ⦄ {obs} (p : replay ≡ hit obs) (valid : Context.Typed [] Γ) where
    private
      sol : Solution Γ src a
      sol = want , fst (verified p)
    source-trace : Trace Γ key src a (snd obs)
    source-trace = trace valid (sol ∷ []) (cong (calls ∘ snd) (snd (verified p)))
    open Application r a sol public
      using (term; target; reduced; reduces; preserves; reflexivity)

-- Check the restricted refl(z) rule for a goal f(args) ~= z. The
-- head must reduce to this exact local, even when several locals
-- share a type. Decidability here concerns codes, never semantic Id.
module Compare (Γ : List Code) (key : ℕ) (src : Program) (a : Arguments)
    (z : Code) where
  open Query Γ key src a
  open A miss

  Converts : Derivation → Set
  Converts d = reduced (call miss d) ≡ hit (named z)
  Proof = Σ Derivation Converts

  private
    matches : ∀ v → Dec (v ≡ hit (named z))
    matches v = choice codes v (hit (named z))

    decide : Dec Proof
    decide with check
    ... | no bad = no (bad ∘ fst)
    ... | yes d with matches (reduced (call miss d))
    ...   | yes e = yes (d , e)
    ...   | no bad = no λ { (d′ , e) → bad (subst Converts (coherent d′ d) e) }

  read : Proof → Observation
  read (d , _) = assertion (call miss d) (output d) z

  open Inspect Γ read decide public

  module Kernel ⦃ r : Realization Γ src ⦄ {obs} (p : replay ≡ hit obs) (valid : Context.Typed [] Γ) where
    private
      sol : Solution Γ src a
      sol = miss , fst (fst (verified p))
    source-trace : Trace Γ key src a (snd obs)
    source-trace = trace valid (sol ∷ []) (cong (calls ∘ snd) (snd (verified p)))
    open Application r a sol public
      using (term; target; reduced; reduces; preserves; reflexivity)
    returned-local : Converts (fst (fst (verified p)))
    returned-local = snd (fst (verified p))

module Side (Γ : List Code) (key : ℕ) (src : Program) (a : Arguments)
    (i : ℕ) (l r : Code) (φ : Face ℕ) where
  ends : ⊤ → Bool → Code
  ends _ false = l
  ends _ true = r
  private module F = For (λ _ _ → yes refl) ends (infer Γ) (signature src) a
  open F public using (inputs)
  n : F.Expected (ℕ +ᵈ ⊥)
  n = F.project tt (var (bound i))
  open F.Wall nat? n φ using (module C; cs; Result)
  open F.Wall nat? n φ public using (passes; verdict)

  private
    -- Read and compile the same list, including its clause order.
    rows : ∀ cs → C.Each cs → List (Clause × Solution Γ src a)
    rows [] _ = []
    rows (c ∷ cs) ((t , d , _) , ds) = (tests (arrange c) , hit t , d) ∷ rows cs ds

    observe : Clause × Solution Γ src a → Clause × Call
    observe (c , s) = c , reported Γ key src a s

    align : ∀ xs → map (reported Γ key src a) (map snd xs) ≡ map snd (map observe xs)
    align [] = refl
    align ((c , s) ∷ xs) = cong (reported Γ key src a s ∷_) (align xs)

  read : C.Accepted cs → Observation
  read d = boundary i l r (map observe (rows cs (fst d)))
  private
    to-dec : Result → Dec (C.Accepted cs)
    to-dec (inl d) = yes d
    to-dec (inr bad) = no (C.rejects bad)

  open Inspect Γ read (to-dec verdict) public

  module Kernel ⦃ r : Realization Γ src ⦄ {obs} (p : replay ≡ hit obs) (valid : Context.Typed [] Γ) where
    open Implementation r
    source-trace : Trace Γ key src a (snd obs)
    source-trace = let xs = rows cs (fst (fst (verified p))) in
      trace valid (map snd xs) (trans (align xs) (cong (calls ∘ snd) (snd (verified p))))
    open ForCall.Wall (infer Γ) decode src schema (λ _ _ → yes refl) ends a
      nat? n φ (passes verdict (fst (verified p))) public using (typed; stable; module Point; module Recheck)
