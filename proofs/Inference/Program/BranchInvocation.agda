{-# OPTIONS --safe --without-K #-}

-- Interpret exactly the tree supplied by the termination proof. The
-- evaluator has no fuel, user-supplied schedule or oracle for tags.
open import Foundation
open import Data.Dickson using (Fin)
open import Evidence.Decision using (Choice; hit; miss)
open import Inference.Program.Syntax using (module Language)
import Inference.Program.Operands as O
import Inference.Program.OperandSoundness as Sound
import Inference.Program.OperandSubstitution as Sub
import Inference.Program.Transfers as T
import Inference.Program.Branch as B
open import Inference.Program.BranchRun
open import Inference.Program.BranchSoundness using (module For; Answer; some; none)
import Inference.Program.BranchSubstitution as Mapping
import Inference.Program.Returns as Returns
import Inference.Program.CallTrace as History
import Inference.Program.Replay as R

module Inference.Program.BranchInvocation {m : ℕ} (D : Language.Program (Fin m)) (q : R.Query m)
    (plan : Returns.Shape (Fin m) (R.Query.witness q))
    (s : O.Signature) (mode : B.Mode) (formed : T.Header.Formed s) where

open Language (Fin m) using (Term; Env; Value)
open History D q plan using (Tree; node; module Visit; same-arguments; Descent; down)
open Descent using (subtree)
open import Inference.Program.Telescope D using (Evaluated)
import Inference.Program.SourcePath D as Path
import Inference.Program.Substitution D as Data

private
  variable
    ℓ k : Level
    X : Set ℓ
    f g : Term
    v w : Value
    γ ξ : Env
  n = O.count s

-- Each hop pairs the caller's data row with a position in that
-- row's return block. The newest hop is at the front. In particular
-- the two identical calls in join(f(x), f(x)) have distinct addresses.
Address = List (List ℕ × List ℕ)
Label = Address × List ℕ × Env
Trace = Tree s mode

-- A replacement may depend on the specialized caller, change a tag,
-- or ignore the old answer entirely. The unmodified program is the
-- identity replacement. Logs cannot be supplied by a replacement.
Edit : Set ℓ → Set ℓ
Edit X = Address → Frame X → Choice X → Choice X

original : Edit X
original _ _ y = y

module Execute {ℓ} {X : Set ℓ} (d : X) where
  private module E = Run d s mode

  walk : Edit X → Address → Trace f v γ → Frame X → Reply Label X
  walk {γ = γ} edit pos (node {path = path} {b = b} _ _ kids) a =
    let y , log = E.run b (λ i → walk edit ((path , B.location i) ∷ pos) (subtree (kids i))) a empty
    in edit pos a y , enter (pos , path , γ) ∷ log

  apply : Trace f v γ → Frame X → Reply Label X
  apply = walk original []

  -- Equal pure calls agree even when executed at different source
  -- positions. They may have different proof trees and labels. The
  -- equality is on the answer only, never on their event histories.
  determined : ∀ left right (h : Trace f v γ) (j : Trace g w γ) a →
    fst (walk original left h a) ≡ fst (walk original right j a)
  determined left right (node {path = p} {b = b} x _ hs) (node y _ js) a
    with Path.determined (Visit.arrived x) (Visit.arrived y)
  ... | refl , refl = E.agrees b (λ i → walk original (loc i left) (subtree (hs i)))
      (λ i → walk original (loc i right) (subtree (js i))) below a empty
    where
    loc : ∀ {ts c} → B.Site ts c b → Address → Address
    loc i pos = (p , B.location i) ∷ pos

    below : ∀ {ts c} (i : B.Site ts c b) u →
      fst (walk original (loc i left) (subtree (hs i)) u) ≡
      fst (walk original (loc i right) (subtree (js i)) u)
    below i u with hs i | js i
    ... | down δ v′ ps _ h | down δ′ w′ qs _ j with same-arguments ps qs
    ...   | refl = determined (loc i left) (loc i right) h j u

  simultaneous : ∀ {ξ ts c} (h j : Descent (Trace f) v ξ ts c) left right a →
    fst (walk original left (subtree h) a) ≡ fst (walk original right (subtree j) a)
  simultaneous (down _ _ ps _ h) (down _ _ qs _ j) left right a with same-arguments ps qs
  ... | refl = determined left right h j a

  module Typed {k} (P : ℕ → List X → X → Set k) where
    open For d P s mode

    Admissible : Edit X → Set (ℓ ⊔ k)
    Admissible edit = ∀ pos a → Valid a → ∀ {y} → Delivers a y → Delivers a (edit pos a y)

    -- A continuation may rely on equal answers at specifically named
    -- positions. Preserve exactly those equations, including in lower
    -- nodes. A block without conversions imposes no such constraint.
    Respects : Edit X → Address → Trace f v γ → Set (ℓ ⊔ k)
    Respects edit pos (node {path = path} {b = b} _ _ kids) =
      let h = λ {ts c} (i : B.Site ts c b) → walk edit ((path , B.location i) ∷ pos) (subtree (kids i))
      in (∀ a → (p : Valid a) → let module U = Input.Block p b h in U.Satisfies U.obligations) ×
        (∀ {ts c} (i : B.Site ts c b) → Respects edit ((path , B.location i) ∷ pos) (subtree (kids i)))

    pure : ∀ pos (tree : Trace f v γ) → Respects original pos tree
    pure pos (node {path = path} {b = b} _ (_ , linked) kids) =
      at-node , λ i → pure (loc i) (subtree (kids i))
      where
      loc : ∀ {ts c} → B.Site ts c b → Address
      loc i = (path , B.location i) ∷ pos
      h : Handlers Label X b
      h i = walk original (loc i) (subtree (kids i))
      at-node : ∀ a → (p : Valid a) → let module U = Input.Block p b h in U.Satisfies U.obligations
      at-node a p = U.follows (λ {ts} {c} i j →
        simultaneous (kids i) (kids j) (loc i) (loc j) (E.advance a c)) linked
        where module U = Input.Block p b h

    plug : ∀ {edit} → Admissible edit → ∀ pos (tree : Trace f v γ) → Respects edit pos tree →
      ∀ a → Valid a → Delivers a (fst (walk edit pos tree a))
    plug {edit = edit} ok pos (node {path = path} {b = b} _ (typed , _) kids) (eq , rest) a p =
      ok pos a p (Input.Block.closed p b
        (λ i → walk edit ((path , B.location i) ∷ pos) (subtree (kids i))) typed (eq a p)
        (λ i → plug ok ((path , B.location i) ∷ pos) (subtree (kids i)) (rest i)))

    preserves : (tree : Trace f v γ) → ∀ a → Valid a → Delivers a (fst (apply tree a))
    preserves t = plug {edit = original} (λ _ _ _ h → h) [] t (pure [] t)

-- The same induction works for the identity on machine inputs and
-- for a later simultaneous assignment to their open slots. Compare
-- paths and evaluated arguments, never the proof trees as functions.
private
  record Route (move : Env → Env) : Set where
    field
      reaches : ∀ {a γ ξ} → Path.Reaches (Path.body-at [] plan γ) a ξ →
        Path.Reaches (Path.body-at [] plan (move γ)) a (move ξ)
      args : ∀ {ts ξ δ} → Evaluated ξ (R.Query.types q) ts δ →
        Evaluated (move ξ) (R.Query.types q) ts (move δ)

  unchanged : Route id
  unchanged = record { reaches = id ; args = id }

  rebind : ∀ σ → Route (Data.env σ)
  rebind σ = record { reaches = Path.Later.replay-path σ ; args = History.Later.arguments D q plan σ }

module Later {ℓ k} {X : Set ℓ} {Y : Set k} (d : X) (e : Y) (r : X → Y) (base : r d ≡ e) where
  module S = Sub.Map {d = d} {e = e} r base
  Compatible : Edit X → Edit Y → Set (ℓ ⊔ k)
  Compatible edit edit′ = ∀ pos a b → S.Related a b → ∀ y →
    turn r (edit pos a y) ≡ edit′ pos b (turn r y)

  private
    module Compare (move : Env → Env) (route : Route move) where
      label : Label → Label
      label (pos , path , xs) = pos , path , move xs
      module M = Mapping d e r base label s mode

      -- At each common site, uniqueness of the argument telescope
      -- fixes the next caller. The same proof covers arbitrarily
      -- many uses of a repeated source occurrence.
      plug-law : ∀ {edit edit′} → Compatible edit edit′ → ∀ pos (h : Trace f v γ) (j : Trace g w (move γ)) →
        ∀ a b → S.Related a b →
        M.reply (Execute.walk d edit pos h a) ≡ Execute.walk e edit′ pos j b
      plug-law {γ = γ} {edit = edit} {edit′ = edit′} law pos
          (node {path = path} {b = t} x _ hs) (node y _ js) a b related
        with Path.determined (Route.reaches route (Visit.arrived x)) (Visit.arrived y)
      ... | refl , refl =
        let agree = M.natural t (λ i → Execute.walk d edit (loc i) (subtree (hs i)))
                      (λ i → Execute.walk e edit′ (loc i) (subtree (js i))) below a b related empty
        in cong₂ _,_ (trans (law pos a b related _) (cong (edit′ pos b) (cong fst agree)))
             (cong (enter (pos , path , move γ) ∷_) (cong snd agree))
        where
        loc : ∀ {ts c} → B.Site ts c t → Address
        loc i = (path , B.location i) ∷ pos

        below : ∀ {ts c} (i : B.Site ts c t) u w → S.Related u w →
          M.reply (Execute.walk d edit (loc i) (subtree (hs i)) u) ≡
          Execute.walk e edit′ (loc i) (subtree (js i)) w
        below i u w p with hs i | js i
        ... | down δ v′ ps _ h | down δ′ w′ qs _ j with same-arguments (Route.args route ps) qs
        ...   | refl = plug-law law (loc i) h j u w p

      commutes : (h : Trace f v γ) (j : Trace g w (move γ)) → ∀ a b → S.Related a b →
        M.reply (Execute.apply d h a) ≡ Execute.apply e j b
      commutes = plug-law {edit = original} {edit′ = original} (λ _ _ _ _ _ → refl) []

  module Fixed = Compare id unchanged
  module Rebound (σ : ℕ → Value) = Compare (Data.env σ) (rebind σ)

  natural : (h : Trace f v γ) → ∀ a b → S.Related a b →
    turn r (fst (Execute.apply d h a)) ≡ fst (Execute.apply e h b)
  natural h a b p = cong fst (Fixed.commutes h h a b p)

-- The free interpretation is a source typing derivation at the open
-- fields. It is obtained independently of the interpretation below.
module Applied (tree : Trace f v γ) where
  private
    module F = Sound.Free s
    seed : Frame O.Expr
    seed = O.variables n , O.use , O.unchanged
    open-run = Execute.apply O.absent tree seed

  actual = fst open-run
  events = snd open-run

  derivation : Answer mode (F.Member n (O.result s)) actual
  derivation = subst (λ ps → Answer mode (F.Member n ps) actual) (F.declared formed)
    (Execute.Typed.preserves O.absent F.Member tree seed F.initial)

  module With {ℓ k} {X : Set ℓ} (d : X) (P : ℕ → List X → X → Set k)
      {xs : List X} {ops : O.Algebra X}
      (p : Sound.AtIndex.Input d P s O.unchanged xs ops) where
    private
      module T′ = Sound.AtIndex d P s
      module I = Sub.Instantiate d ops xs []
      evaluate = O.Eval.value d ops xs
      module N = Later O.absent d evaluate refl
      start : Frame X
      start = xs , ops , O.unchanged
      run = Execute.apply d tree start
      related : N.S.Related seed start
      related = I.supplied (T′.Input.arity-ok p) , I.interprets , λ _ _ → refl

    inferred = T′.Input.motive p
    value = fst run
    read-term = turn evaluate actual

    private
      realize : ∀ {y} → Answer mode (F.Member n (O.result s)) y → Answer mode (P n inferred) (turn evaluate y)
      realize (none eq) = none eq
      realize (some h) = some (T′.Step.instantiate p h)

    from-source : Answer mode (P n inferred) read-term
    from-source = realize derivation

    preserves : Answer mode (P n inferred) value
    preserves = Execute.Typed.preserves d P tree start p

    -- This compares the complete log as well. Equal final values
    -- cannot hide a missing sibling, an unused child or a wrong row.
    replay : N.Fixed.M.reply open-run ≡ run
    replay = N.Fixed.commutes tree tree seed start related

    -- Independent certificates for the same declaration may use
    -- different order proofs. The answer and every event agree.
    same-run : ∀ {g w} (again : Trace g w γ) → run ≡ Execute.apply d again start
    same-run again = trans (sym replay) (N.Fixed.commutes tree again seed start related)

    computes : read-term ≡ value
    computes = cong fst replay

    -- Substitute in the data environment as well as in the open
    -- fields and callbacks. The second derivation may be obtained by
    -- checking the specialized call again, with its own proof tree.
    module Under (σ : ℕ → Value) {g w} (again : Trace g w (Data.env σ γ)) where
      specialized = Execute.apply d again start

      agrees : N.Rebound.M.reply σ open-run ≡ specialized
      agrees = N.Rebound.commutes σ tree again seed start related

      converted : read-term ≡ fst specialized
      converted = cong fst agrees

      typed : Answer mode (P n inferred) (fst specialized)
      typed = subst (Answer mode (P n inferred)) converted from-source

  same-source : ∀ {g w} (again : Trace g w γ) → open-run ≡ Execute.apply O.absent again seed
  same-source = With.same-run O.absent F.Member F.initial
