{-# OPTIONS --safe --without-K #-}

-- A constructor opens its declared telescope, not a telescope inferred
-- from the order of tests in a row. The full match runs on the symbolic
-- constructor. Thus the very operands of the selected body, including
-- captures from guards, are the inputs to dependent call checking.
open import Inference.Program.Syntax hiding (fields)

module Inference.Program.Motive {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name hiding (body; result; domains)
open import Inference.Program.Machine D using (run; _▷_; _↝_; return)
open import Inference.Program.Elimination D
open import Inference.Program.Constructor D public
open import Evidence.Decision using (Witness; extract)
open import Data.Decision using (accepts; from-yes; from-no)
import Inference.Program.Substitution D as Sub
open T using (Code; ref; rigid; fn; args)

private
  _>>=_ = then-match

-- The proof of a computed motive uses the same selected-body machine
-- as an ordinary result. A type constant follows the field slots. No
-- normalization oracle chooses which type the value arm must inhabit.
module Compute (fuel : ℕ) (c : Constructor) (constants : List T.Pattern) (family : Term) where
  open Constructor c

  names = projections 0 (length types) ++ constants
  caller = environment (length constants)
  start = run family caller ▷ []
  question = select-body fuel start

  record Reduction : Set where
    constructor reduced
    field
      branch : Selection start
      i : ℕ
      domain : T.Pattern
      picked : question ≡ hit branch
      op : Selection.operator branch ≡ neutral i
      args′ : Selection.arguments branch ≡ []
      known : T.lookup i names ≡ hit domain

    open Selection branch public

    private
      gives : ∀ σ → Applies (Sub.val σ operator) (Sub.env σ arguments) (σ i)
      gives σ rewrite op | args′ = ready

    -- A use as the next field type sees the preceding fields. A use
    -- as the result type additionally has the whole subject at zero.
    result = Sp.project domain
    runs = λ σ → finishes σ (gives σ)
    conversion = λ σ → converts σ (gives σ)

    on-input : ∀ xs → length types ≡ length xs → ∀ σ k →
      (run family (make head xs ∷ Sub.env σ (variables 0 (length constants))) ▷ k) ↝
      (return (prefix xs σ i) ▷ k)
    on-input xs h σ k = subst
      (λ ys → (run family ys ▷ k) ↝ (return (prefix xs σ i) ▷ k))
      (open-at (length constants) xs h σ) (runs (prefix xs σ) k)

  reduce : Choice Reduction
  reduce with question in q
  ... | miss = miss
  ... | hit a with Selection.operator a in o | Selection.arguments a in vs
  ...   | neutral i | [] with T.lookup i names in p
  ...     | miss = miss
  ...     | hit t = hit (reduced a i t q o vs p)
  reduce | hit a | _ | _ = miss

-- Prior 0 in a motive is the whole matched subject. Prior (1 + i)
-- is a projection in declaration order. A callback signature has its
-- own telescope with ordinary prior indices starting at zero.
data Target : Set where
  direct : T.Pattern → Target
  computed : List T.Pattern → Term → Target

projection : ℕ → List T.Pattern → Choice T.Pattern
projection i ps = then-match (T.lookup i ps) λ p → hit (Sp.project p)

record Source : Set where
  constructor source
  field
    parameters : List T.Declaration
    target : Target
    term : Term

data Gives (fuel : ℕ) (c : Constructor) : Target → T.Pattern → Set where
  opened : ∀ p → Gives fuel c (direct p) (slots-in (Constructor.head c) p)
  evaluated : ∀ {cs t} (r : Compute.Reduction fuel c cs t) →
    Gives fuel c (computed cs t) (Compute.Reduction.result r)

reduction : ∀ {fuel c cs t p} → Gives fuel c (computed cs t) p → Compute.Reduction fuel c cs t
reduction (evaluated r) = r

specialize : ∀ fuel c goal → Choice (Σ T.Pattern (Gives fuel c goal))
specialize _ c (direct p) = hit (slots-in (Constructor.head c) p , opened p)
specialize fuel c (computed cs t) = do
  r ← Compute.reduce fuel c cs t
  hit (Compute.Reduction.result r , evaluated r)

private
  direct-motive : ∀ {fuel c goal p r} → Gives fuel c goal p → goal ≡ direct r →
    p ≡ slots-in (Constructor.head c) r
  direct-motive (opened _) refl = refl
  direct-motive (evaluated _) ()

  constant : Code → T.Declaration
  constant t = fn [] [] (rigid t)

classify-slot : List Code → Code → Choice Code
classify-slot ts (ref (inl (suc (suc (suc (suc (suc i))))))) = T.lookup i ts
classify-slot _ _ = miss

private
  resolve : List T.Declaration → Value → Choice T.Declaration
  resolve fs (neutral i) = T.lookup i fs
  resolve _ one = hit (constant unit-type)
  resolve _ _ = miss

-- Missing a field or exhausting the machine is not a negative typing
-- proof. Decide the conversion only after elaborating the whole site.
module Review (fuel : ℕ) (q : Source) (c : Constructor) where
  open Constructor c
  open Source q

  caller = environment (length parameters)
  start = run term caller ▷ []
  probe = select-body fuel start
  fields = quote-all fresh
  subject-code = quote-one value
  normalization = specialize fuel c target

  replace : (xs : Env) → length types ≡ length xs → (σ : Substitution) →
    Sub.env (prefix xs σ) caller ≡ make head xs ∷ Sub.env σ (variables 0 (length parameters))
  replace = open-at (length parameters)

  -- Every concrete caller with the declared arities is an instance.
  -- In particular a repeated value or a non-data argument requires no
  -- equality test or readback at the new caller.
  module Caller (xs ys : Env) (h : length types ≡ length xs)
      (e : length parameters ≡ length ys) (tail : Substitution) where
    σ = prefix xs (prefix ys tail)
    concrete = make head xs ∷ ys

    instance-of : Sub.env σ caller ≡ concrete
    instance-of = trans (replace xs h (prefix ys tail))
      (cong (make head xs ∷_) (trans (cong (λ m → Sub.env (prefix ys tail) (variables 0 m)) e)
        (supplied ys tail)))

  constructor-types : List Code → Choice (T.Prefix × List Code)
  constructor-types = Sp.specialize (T.prefix [] []) (map T.ordinary types)

  record Site : Set where
    constructor site
    field
      branch : Selection start
      motive : T.Pattern
      computes : Gives fuel c target motive
      field-codes : List Code
      scrutinee : Code
      scope : T.Prefix
      domains : List Code
      callee : T.Declaration
      operands : List Code
      expected : Code
      picked : probe ≡ hit branch
      positions : fields ≡ hit field-codes
      quoted : subject-code ≡ hit scrutinee
      declared : constructor-types field-codes ≡ hit (scope , domains)
      resolved : resolve (map constant domains ++ parameters) (Selection.operator branch) ≡ hit callee
      quoted-arguments : quote-all (Selection.arguments branch) ≡ hit operands
      wanted : T.inst [] (scrutinee ∷ field-codes) motive ≡ hit expected

    open Selection branch public
    infer = classify-slot domains
    actuals = args [] operands
    module Check = T.In.Apply infer callee actuals (hit expected)
    module Infer = T.In.Apply infer callee actuals miss
    module Feed = T.Over infer
    verdict = accepts Check.check
    accept = from-yes Check.check
    reject = from-no Check.check

    -- The classifier recovered from the declared prefix agrees with
    -- the actual projection in the motive, even for omitted fields.
    projected : ∀ i → projection i types ≡ hit motive → T.lookup i domains ≡ hit expected
    projected i h with T.lookup i types in p | h
    ... | miss | ()
    ... | hit t | e = trans (Sp.field-type [] [] types field-codes declared i p)
      (trans (sym (Sp.projected [] field-codes scrutinee t))
        (trans (cong (T.inst [] (scrutinee ∷ field-codes)) (T.inj e)) wanted))

    -- Substitute the entire constructor in the motive. This works
    -- for any number of occurrences of the subject and its projections.
    reconstructed : T.inst [] field-codes expression ≡ hit scrutinee
    reconstructed = trans (assemble fresh (sym fresh-size) positions) quoted
      where
      size′ : ∀ i n → length (variables i n) ≡ n
      size′ i zero = refl
      size′ i (suc n) = cong suc (size′ (suc i) n)
      fresh-size = size′ 0 (length types)

    rebuilt : T.inst [] field-codes (Sp.rebuild expression motive) ≡ hit expected
    rebuilt = trans (Sp.rebuilt [] field-codes expression motive reconstructed) wanted

    callback-result : ∀ {p} → target ≡ direct p →
      T.inst [] field-codes (T.result (handler-type p)) ≡ hit expected
    callback-result e = trans
      (cong (λ t → T.inst [] field-codes (Sp.rebuild expression t)) (sym (direct-motive computes e))) rebuilt

    module AtCaller (xs ys : Env) (h : length types ≡ length xs)
        (e : length parameters ≡ length ys) (tail : Substitution) where
      open Caller xs ys h e tail
      enters-body : ∀ k → (run term concrete ▷ k) ↝ (run body (Sub.env σ locals) ▷ k)
      enters-body k = subst (λ ρ → (run term ρ ▷ k) ↝ (run body (Sub.env σ locals) ▷ k))
        instance-of (continue-at σ k)

      returns : ∀ {v} → Applies (Sub.val σ operator) (Sub.env σ arguments) v →
        ∀ k → (run term concrete ▷ k) ↝ (return v ▷ k)
      returns {v} p k = subst (λ ρ → (run term ρ ▷ k) ↝ (return v ▷ k))
        instance-of (finishes σ p k)

    module Inferred (ok : accepts Infer.check ≡ true) where
      derivation = from-yes Infer.check ok
      obtained = Infer.output derivation
      application = Feed.assemble callee actuals miss derivation
      actual-types = Feed.domains (T.telescope callee) application

    module Checked (d : Check.Derivation) where
      spine = Feed.assemble callee actuals (hit expected) d
      inputs = Feed.domains (T.telescope callee) spine
      order = Feed.source-order (T.implicit callee) (T.slots callee) spine
      result = T.In.checked-result infer callee actuals expected (snd d)
      module After (σ : ℕ ⊎ ℕ → Code) where
        open Sp.Under σ
        open Sp.Under.Call σ infer callee actuals expected d public

        fields-after : Sp.specialize (T.prefix [] []) (map slot (map T.ordinary types))
            (map act field-codes) ≡ hit (ctx scope , map act domains)
        fields-after = trans (commute (T.prefix [] []) (map T.ordinary types) field-codes)
          (cong image declared)

        motive-after : T.inst [] (act scrutinee ∷ map act field-codes) (pat motive) ≡ hit (act expected)
        motive-after = trans (instantiate [] (scrutinee ∷ field-codes) motive) (cong option wanted)

  inspect : Choice Site
  inspect with probe in p | fields in h | subject-code in r | normalization
  ... | hit b | hit xs | hit x | hit (goal , z) with constructor-types xs in u
  ...   | miss = miss
  ...   | hit (ρ , ts) with resolve (map constant ts ++ parameters) (Selection.operator b) in f
                    | quote-all (Selection.arguments b) in a | T.inst [] (x ∷ xs) goal in t
  ...     | hit d | hit vs | hit y = hit (site b goal z xs x ρ ts d vs y p h r u f a t)
  ...     | _ | _ | _ = miss
  inspect | _ | _ | _ | _ = miss

  module Found (w : Witness inspect) where
    evidence = extract inspect w
    open Site evidence public

    module Accepted (ok : verdict ≡ true) = Checked (accept ok)
