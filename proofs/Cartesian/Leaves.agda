{-# OPTIONS --safe --without-K #-}

-- Factor a genuine infinite trace into its shared control tree and
-- its return labels. A leaf occurs ONCE, at its first observation.
module Cartesian.Leaves where

open import Foundation
open import Cartesian.Faces using (end)
open import Cartesian.Uniform using (generic)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Dependent using (Fib)
open import Cartesian.Container using (IsSet; Pos; discrete; module SetRules)
open import Cartesian.Guarded using (Cut; cut; module Model)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; compose)
open import Cartesian.Singular using (module Orders)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

private
  variable
    i j k : Level

  inverse : ∀ {A : Set i} {B : Set j} → Iso A B → Iso B A
  inverse e = iso (decode e) (encode e) (forth e) (back e)

  Has : ∀ {A : Set i} {B : Set} → (A → B) → B → Set i
  Has {A = A} f y = Σ A λ x → f x ≡ y

  equal : ∀ {A : Set i} {B : Set} {f : A → B} {y} {x z : Has f y} →
          IsSet B → fst x ≡ fst z → x ≡ z
  equal {x = a , p} {.a , q} s refl = cong (_ ,_) (s p q)

  left : ∀ {A : Set i} {B : Set j} {C : Set k} → Iso A B → Iso (A × C) (B × C)
  encode (left e) (a , c) = encode e a , c
  decode (left e) (b , c) = decode e b , c
  back (left e) (a , c) = cong (_, c) (back e a)
  forth (left e) (b , c) = cong (_, c) (forth e b)

module Control (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  open Model R S commands using (Head; request; delay; done; node; module Node)
  open Trees R S commands using (Program; View; module T; module Map)
  open Derived R using (funext)
  open SetRules R using (prop)

  Tree = Program ⊤
  Shape = View ⊤
  private
    module Shapes = T.Cubes ⊤ (λ _ _ _ → prop (λ _ _ → refl))

  discrete-tree : IsSet Tree
  discrete-tree = Shapes.traces generic (end false) tt

  discrete-shape : ∀ n → IsSet (Shape n)
  discrete-shape n = Shapes.views n generic (end false) tt

  Branch : Set i → ℕ → Head → Set i
  Branch X n h = Fib (T.branch X n h) generic (end false) tt
  Exit : ∀ n h → Branch ⊤ n h → Set
  Last : ∀ n → Shape (suc n) → Set
  Last n (h , k) = Σ (Pos node h) λ r → Exit n h (k r)
  Exit zero done _ = ⊤
  Exit zero delay _ = ⊥
  Exit zero (request _) _ = ⊥
  Exit (suc n) done _ = ⊥
  Exit (suc n) delay t = Last n t
  Exit (suc n) (request _) t = Last n t

  -- All leaves visible in a finite prefix, including older ones.
  Here : ∀ n h → Branch ⊤ n h → Set
  Place : ∀ n → Shape n → Set
  Place zero _ = ⊥
  Place (suc n) (h , k) = Σ (Pos node h) λ r → Here n h (k r)
  Here n done _ = ⊤
  Here n delay s = Place n s
  Here n (request _) s = Place n s

  Leaf : Tree → Set
  Leaf s = Σ ℕ λ n → Last n (T.observe s (suc n))

  TreeOf : Set i → Set i
  TreeOf X = Σ Tree λ s → Leaf s → X

  private
    unique : ∀ n h → IsSet (Branch ⊤ n h)
    unique n done = prop (λ _ _ → refl)
    unique n delay = discrete-shape n
    unique n (request _) = discrete-shape n

  module Colour {i} (X : Set i) where
    module Erase = Map (λ (_ : X) → tt)
    Label : ∀ n → Shape n → Set i
    Label n = Has (Erase.go n)
    Part : ∀ n h → Branch ⊤ n h → Set i
    Part n h = Has (Erase.part n h)
    same : ∀ n {s} {a b : Label n s} → fst a ≡ fst b → a ≡ b
    same n = equal (discrete-shape n)

    -- Fixing the erased node leaves one independent labelling for
    -- every reply. Only paths of the erased tree need be unique.
    module Root (n : ℕ) (h : Head) (k : Pos node h → Branch ⊤ n h) where
      Children = ∀ r → Part n h (k r)

      private
        take : ∀ {s} (z : View X (suc n)) → Erase.go (suc n) z ≡ s →
               ∀ r → Part n (fst s) (snd s r)
        take (h , g) refl r = g r , refl

        value : ∀ (g : Pos node h → Branch X n h)
                (p : Erase.go (suc n) (h , g) ≡ (h , k)) r →
                fst (take (h , g) p r) ≡ g r
        value g p r = trans (align _ p r)
          (cong (λ e → Node.read (h , g) e r) (discrete node (cong fst p) refl))
          where
            align : ∀ s (e : Erase.go (suc n) (h , g) ≡ s) r →
                    fst (take (h , g) e r) ≡ Node.read (h , g) (cong fst e) r
            align ._ refl _ = refl

      split : Iso (Label (suc n) (h , k)) Children
      encode split (z , p) = take z p
      decode split b = (h , (λ r → fst (b r))) , cong (h ,_) (funext λ r → snd (b r))
      back split (z , p) = same (suc n) (recover z p)
        where
          recover : ∀ (y : View X (suc n)) {s} (e : Erase.go (suc n) y ≡ s) →
                    (fst s , (λ r → fst (take y e r))) ≡ y
          recover (s , g) refl = refl
      forth split b = funext λ r → equal (unique n h) (value _ (snd (decode split b)) r)

    -- Also represent every finite observation, independently of
    -- the compatibility data in a full program.
    labels : ∀ n s → Iso (Label n s) (Place n s → X)
    at-head : ∀ n h s → Iso (Part n h s) (Here n h s → X)
    encode (labels zero cut) z = λ ()
    decode (labels zero cut) _ = cut , refl
    back (labels zero cut) z = same zero refl
    forth (labels zero cut) z = funext λ ()
    labels (suc n) (h , k) = compose (Root.split n h k) parts
      where
        parts : Iso (Root.Children n h k) (Place (suc n) (h , k) → X)
        encode parts g (r , t) = encode (at-head n h (k r)) (g r) t
        decode parts u r = decode (at-head n h (k r)) λ t → u (r , t)
        back parts g = funext λ r → back (at-head n h (k r)) (g r)
        forth parts u = funext λ { (r , t) →
          cong (λ f → f t) (forth (at-head n h (k r)) (λ v → u (r , v))) }
    encode (at-head n done tt) (x , p) _ = x
    decode (at-head n done tt) f = f tt , refl
    back (at-head n done tt) _ = equal (unique n done) refl
    forth (at-head n done tt) _ = refl
    at-head n delay s = labels n s
    at-head n (request _) s = labels n s

    Prefix : ℕ → Set i
    Prefix n = Σ (Shape n) λ s → Place n s → X

    finite : ∀ n → Iso (View X n) (Prefix n)
    encode (finite n) z = Erase.go n z , encode (labels n _) (z , refl)
    decode (finite n) (s , u) = fst (decode (labels n s) u)
    back (finite n) z = cong fst (back (labels n _) (z , refl))
    forth (finite n) (s , u) =
      trans (pack (decode (labels n s) u)) (cong (s ,_) (forth (labels n s) u))
      where
        pack : ∀ {s} (z : Label n s) → encode (finite n) (fst z) ≡ (s , encode (labels n s) z)
        pack (z , refl) = refl

    private
      -- Assemble one layer of smaller splittings.
      collect : ∀ {H : Set} {Z : H → Set} {A B : H → Set i} →
                (∀ r → Iso (A r) (B r × (Z r → X))) →
                Iso (∀ r → A r) ((∀ r → B r) × (Σ H Z → X))
      encode (collect e) g = (λ r → fst (encode (e r) (g r))) ,
                             (λ p → snd (encode (e (fst p)) (g (fst p))) (snd p))
      decode (collect e) (f , u) r = decode (e r) (f r , λ t → u (r , t))
      back (collect e) g = funext λ r → back (e r) (g r)
      forth (collect e) (f , u) = cong₂ _,_
        (funext λ r → cong fst (forth (e r) (f r , λ t → u (r , t))))
        (funext λ { (r , t) → cong (λ a → snd a t) (forth (e r) (f r , λ v → u (r , v))) })

      unique-empty : ∀ f g → _≡_ {A = ⊥ → X} f g
      unique-empty f g = funext λ ()

      none : ∀ {A : Set i} → Iso A (A × (⊥ → X))
      encode none a = a , λ ()
      decode none = fst
      back none a = refl
      forth none (a , f) = cong (a ,_) (unique-empty _ f)

      first : ∀ h s → Iso (Part zero h s) (Cut {i} × (Exit zero h s → X))
      encode (first done tt) (x , p) = cut , λ _ → x
      decode (first done tt) (_ , f) = f tt , refl
      back (first done tt) z = equal (unique zero done) refl
      forth (first done tt) z = refl
      encode (first delay cut) _ = cut , λ ()
      decode (first delay cut) _ = cut , refl
      back (first delay cut) z = equal (discrete-shape zero) refl
      forth (first delay cut) z = cong (cut ,_) (unique-empty _ _)
      encode (first (request c) cut) _ = cut , λ ()
      decode (first (request c) cut) _ = cut , refl
      back (first (request c) cut) z = equal (discrete-shape zero) refl
      forth (first (request c) cut) z = cong (cut ,_) (unique-empty _ _)

      begin : ∀ {H : Set} → Iso (H → Cut {i}) (Label zero cut)
      encode begin _ = cut , refl
      decode begin _ _ = cut
      back begin _ = refl
      forth begin t = same zero refl

    less : ∀ n → Shape (suc n) → Shape n
    less n = T.drop ⊤ n {generic} {end false} {tt}
    prior : ∀ n h → Branch ⊤ (suc n) h → Branch ⊤ n h
    prior n h = T.tail ⊤ n h {generic} {end false} {tt}

    peel : ∀ n s → Iso (Label (suc n) s) (Label n (less n s) × (Last n s → X))
    child : ∀ n h s → Iso (Part (suc n) h s) (Part n h (prior n h s) × (Exit (suc n) h s → X))

    peel zero (h , k) = compose (Root.split zero h k)
      (compose (collect (λ r → first h (k r))) (left begin))
    peel (suc n) (h , k) = compose (Root.split (suc n) h k)
      (compose (collect (λ r → child n h (k r))) (left (inverse (Root.split n h (prior n h ∘ k)))))
    child n done tt = none
    child n delay s = peel n s
    child n (request _) s = peel n s

    -- The earlier colours really are the truncated observation.
    earlier : ∀ n s (z : Label (suc n) s) →
              fst (fst (encode (peel n s) z)) ≡ T.drop X n (fst z)
    next : ∀ n h s (z : Part (suc n) h s) →
           fst (fst (encode (child n h s) z)) ≡ T.tail X n h (fst z)
    earlier zero (h , k) _ = refl
    earlier (suc n) ._ ((h , k) , refl) =
      cong (h ,_) (funext λ r → next n h _ (k r , refl))
    next n done tt z = refl
    next n delay s z = earlier n s z
    next n (request _) s z = earlier n s z

    -- Reindex the preceding stage along a truncation of the shape.
    module Fixed (s : Tree) where
      obs = T.observe s
      V : ℕ → Set i
      V n = Label n (obs n)
      private
        move : ∀ n {a b} → a ≡ b → Iso (Label n a) (Label n b)
        move n refl = iso id id (λ _ → refl) (λ _ → refl)
        carries : ∀ n {a b} (p : a ≡ b) z → fst (encode (move n p) z) ≡ fst z
        carries n refl _ = refl

      split : ∀ n → Iso (V (suc n)) (V n × (Last n (obs (suc n)) → X))
      split n = compose (peel n (obs (suc n))) (left (move n (T.truncate s n)))
      forget : ∀ n z → fst (fst (encode (split n) z)) ≡ T.drop X n (fst z)
      forget n z = trans (carries n (T.truncate s n) _) (earlier n _ z)

      module Paint (f : Leaf s → X) where
        colours : ∀ n → V n
        colours zero = cut , refl
        colours (suc n) = decode (split n) (colours n , λ r → f (n , r))

        program : Program X
        T.observe program n = fst (colours n)
        T.truncate program n = trans (sym (forget n (colours (suc n))))
          (cong (fst ∘ fst) (forth (split n) (colours n , λ r → f (n , r))))

        records : ∀ n → snd (encode (split n) (colours (suc n))) ≡ (λ r → f (n , r))
        records n = cong snd (forth (split n) (colours n , _))

    shape : Program X → Tree
    shape = Erase.lift

    values : ∀ z → Leaf (shape z) → X
    values z (n , r) = snd (encode (peel n _) (T.observe z (suc n) , refl)) r

    read : Program X → TreeOf X
    read z = shape z , values z

    write : TreeOf X → Program X
    write (s , f) = Fixed.Paint.program s f

    back-to-program : ∀ z → write (read z) ≡ z
    back-to-program z = T.Equality.ext X λ n → cong fst (recover n)
      where
        open Fixed (shape z)
        open Paint (values z)
        original : ∀ n → V n
        original n = T.observe z n , refl
        recover : ∀ n → colours n ≡ original n
        recover zero = same zero refl
        recover (suc n) =
          let e = split n
              y = original (suc n)
              p = same n (trans (forget n y) (T.truncate z n))
          in trans (cong (decode e) (cong (_, snd (encode e y)) (trans (recover n) (sym p)))) (back e y)

    Stage : ℕ → Set i
    Stage n = Σ (Shape (suc n)) λ s → Last n s → X
    at-depth : ∀ n → TreeOf X → Stage n
    at-depth n (s , f) = T.observe s (suc n) , λ r → f (n , r)

    agree : ∀ (v w : TreeOf X) → fst v ≡ fst w →
            (∀ n → at-depth n v ≡ at-depth n w) → v ≡ w
    agree (s , f) (.s , g) refl e = cong (s ,_) (funext λ { (n , r) → cong (λ a → a r) (each n) })
      where
        inject : ∀ n {a b : Stage n} (p : a ≡ b) →
                 subst (λ y → Last n y → X) (cong fst p) (snd a) ≡ snd b
        inject n refl = refl
        each : ∀ n → (λ r → f (n , r)) ≡ (λ r → g (n , r))
        each n with inject n (e n)
        ... | u with discrete-shape (suc n) (cong fst (e n)) refl
        ... | v = trans (sym (cong (λ p → subst (λ y → Last n y → X) p (λ r → f (n , r))) v)) u

    stage : ∀ n → View X (suc n) → Stage n
    stage n y = Erase.go (suc n) y , snd (encode (peel n _) (y , refl))

    repaint : ∀ n s (z : Label (suc n) s) →
              stage n (fst z) ≡ (s , snd (encode (peel n s) z))
    repaint n ._ (v , refl) = refl

    back-to-tree : ∀ t → read (write t) ≡ t
    back-to-tree (s , f) = agree (read (write (s , f))) (s , f)
      (T.Equality.ext ⊤ (λ n → snd (colours n)))
      (λ n → trans (repaint n (obs (suc n)) (colours (suc n)))
                  (cong (obs (suc n) ,_) (records n)))
      where
        open Fixed s
        open Paint f

    representation : Iso (Program X) (TreeOf X)
    representation = iso read write back-to-program back-to-tree
    module Higher = Orders representation

  -- A map may change the level and all return values. Its effect
  -- on the polynomial representation is postcomposition only.
  relabel : ∀ {X : Set i} {Y : Set j} → (X → Y) → TreeOf X → TreeOf Y
  relabel f (s , c) = s , f ∘ c

  module Change {i j} {X : Set i} {Y : Set j} (f : X → Y) where
    module A = Colour X
    module B = Colour Y
    module F = Map f
    private
      BranchAt : Set k → ℕ → Head → Set k
      BranchAt U n h = Σ (Branch ⊤ n h) λ s → Exit n h s → U

      combine : ∀ n h → (Pos node h → BranchAt Y n h) → B.Stage n
      combine n h c = (h , (λ r → fst (c r))) , λ a → snd (c (fst a)) (snd a)

      piece : ∀ {k} (U : Set k) n h → Branch U n h → BranchAt U n h
      piece U zero done x = tt , λ _ → x
      piece U zero delay _ = cut , λ ()
      piece U zero (request _) _ = cut , λ ()
      piece U (suc n) done _ = tt , λ ()
      piece U (suc n) delay x = Colour.stage U n x
      piece U (suc n) (request _) x = Colour.stage U n x

      mapped : ∀ n h → BranchAt X n h → BranchAt Y n h
      mapped n h (s , v) = s , f ∘ v

      at : ∀ n → A.Stage n → B.Stage n
      at n (s , v) = s , f ∘ v

      step : ∀ n z → B.stage n (F.go (suc n) z) ≡ at n (A.stage n z)
      branch : ∀ n h z → piece Y n h (F.part n h z) ≡ mapped n h (piece X n h z)
      step zero (done , k) = cong (combine zero done) (funext λ r → branch zero done (k r))
      step zero (delay , k) = cong (combine zero delay) (funext λ r → branch zero delay (k r))
      step zero ((request c) , k) = cong (combine zero (request c)) (funext λ r → branch zero (request c) (k r))
      step (suc n) (done , k) = cong (combine (suc n) done) (funext λ r → branch (suc n) done (k r))
      step (suc n) (delay , k) = cong (combine (suc n) delay) (funext λ r → branch (suc n) delay (k r))
      step (suc n) ((request c) , k) = cong (combine (suc n) (request c)) (funext λ r → branch (suc n) (request c) (k r))
      branch zero done x = refl
      branch zero delay _ = cong (cut ,_) (funext λ ())
      branch zero (request _) _ = cong (cut ,_) (funext λ ())
      branch (suc n) done x = cong (tt ,_) (funext λ ())
      branch (suc n) delay x = step n x
      branch (suc n) (request _) x = step n x

    natural : ∀ z → B.read (F.lift z) ≡ relabel f (A.read z)
    natural z = B.agree _ _ (Trees.map-compose R S commands f (λ _ → tt) z)
      (λ n → step n (T.observe z (suc n)))

    map-write : ∀ t → F.lift (A.write t) ≡ B.write (relabel f t)
    map-write t = trans (sym (B.back-to-program _)) (cong B.write
      (trans (natural (A.write t)) (cong (relabel f) (A.back-to-tree t))))

    visible : ∀ n z → encode (B.finite n) (F.go n z) ≡
              (fst (encode (A.finite n) z) , f ∘ snd (encode (A.finite n) z))
    visible zero cut = cong (cut ,_) (funext λ ())
    visible (suc n) (done , g) = refl
    visible (suc n) (delay , g) = cong assemble (funext λ r → visible n (g r))
      where
        assemble : (Pos node delay → B.Prefix n) → B.Prefix (suc n)
        assemble k = (delay , (λ r → fst (k r))) , λ p → snd (k (fst p)) (snd p)
    visible (suc n) (request c , g) = cong assemble (funext λ r → visible n (g r))
      where
        assemble : (Pos node (request c) → B.Prefix n) → B.Prefix (suc n)
        assemble k = (request c , (λ r → fst (k r))) , λ p → snd (k (fst p)) (snd p)

  -- The infinite delay tree has no return positions, even though
  -- a finite observation is available at every depth.
  module Delay where
    open Trees R S commands using (module Silent; silent-map)
    tree : Tree
    tree = Silent.z ⊤

    private
      absent : ∀ n → ¬ Last n (Silent.view ⊤ (suc n))
      absent zero (_ , ())
      absent (suc n) (_ , r) = absent n r

    empty : ¬ Leaf tree
    empty (n , r) = absent n r

    private
      no-choice : ∀ {Y : Set i} (z : TreeOf Y) (h : Leaf tree → Y) →
               fst z ≡ tree → z ≡ (tree , h)
      no-choice (.tree , f) h refl = cong (tree ,_) (funext λ l → abort (empty l))

    write : ∀ (Y : Set i) (h : Leaf tree → Y) → Colour.write Y (tree , h) ≡ Silent.z Y
    write Y h = trans (cong (Colour.write Y)
      (sym (no-choice (Colour.read Y (Silent.z Y)) h (silent-map (λ _ → tt)))))
      (Colour.back-to-program Y (Silent.z Y))
