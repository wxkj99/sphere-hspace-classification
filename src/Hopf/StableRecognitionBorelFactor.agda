{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelFactor where

-- The actual finite F₂ sums underlying one Borel factor
-- Λ(X) ⊗ F₂[Y].  This module supplies the differential, contraction,
-- and projection to the unit.  It does not construct a spectral sequence
-- or compare this factor with actual cohomology.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂; Move; swap; twice; under)
open import Hopf.StableRecognitionParity using (module Free)

-- Linear extension of a partial map of bases: nothing means zero.
-- This uses the existing list quotient, not a replacement free vector space.
module Partial {A B : Type} (f : A → Maybe B) where
  module Source = Free A
  module Target = Free B

  emit : Maybe B → List B → List B
  emit nothing xs = xs
  emit (just x) xs = x ∷ xs

  onList : List A → List B
  onList [] = []
  onList (x ∷ xs) = emit (f x) (onList xs)

  private
    emit-swap : (x y : Maybe B) (xs : List B)
      → Path (F₂ B) Q.[ emit x (emit y xs) ] Q.[ emit y (emit x xs) ]
    emit-swap nothing nothing xs = refl
    emit-swap nothing (just y) xs = refl
    emit-swap (just x) nothing xs = refl
    emit-swap (just x) (just y) xs = Q.eq/ _ _ (swap x y xs)

    emit-twice : (x : Maybe B) (xs : List B)
      → Path (F₂ B) Q.[ emit x (emit x xs) ] Q.[ xs ]
    emit-twice nothing xs = refl
    emit-twice (just x) xs = Q.eq/ _ _ (twice x xs)

    emit-cong : (x : Maybe B) {xs ys : List B}
      → Path (F₂ B) Q.[ xs ] Q.[ ys ]
      → Path (F₂ B) Q.[ emit x xs ] Q.[ emit x ys ]
    emit-cong nothing p = p
    emit-cong (just x) p = cong (Target.prepend x) p

    respects : {xs ys : List A} → Move xs ys
      → Path (F₂ B) Q.[ onList xs ] Q.[ onList ys ]
    respects (swap x y xs) = emit-swap (f x) (f y) (onList xs)
    respects (twice x xs) = emit-twice (f x) (onList xs)
    respects (under x p) = emit-cong (f x) (respects p)

  linear : F₂ A → F₂ B
  linear = Q.rec Q.squash/ (λ xs → Q.[ onList xs ]) (λ _ _ → respects)

  private
    append : (xs ys : List A) → onList (xs ++ ys) ≡ onList xs ++ onList ys
    append [] ys = refl
    append (x ∷ xs) ys with f x
    ... | nothing = append xs ys
    ... | just z = cong (z ∷_) (append xs ys)

  at-zero : linear Source.zeroF ≡ Target.zeroF
  at-zero = refl

  add : (v w : F₂ A)
    → linear (v Source.⊕F w) ≡ linear v Target.⊕F linear w
  add = Q.elimProp2 (λ _ _ → Q.squash/ _ _) λ xs ys →
    cong linear (Source.add-on xs ys)
    ∙ cong Q.[_] (append xs ys)
    ∙ sym (Target.add-on (onList xs) (onList ys))

data Basis : Type where
  power : ℕ → Basis                 -- Y^j, including the unit Y^0
  mixed : ℕ → Basis                 -- XY^j

Carrier : Type
Carrier = F₂ Basis

module V = Free Basis
module Scalars = Free Unit

zeroC : Carrier
zeroC = V.zeroF

infixl 6 _+C_
_+C_ : Carrier → Carrier → Carrier
_+C_ = V._⊕F_

basis : Basis → Carrier
basis b = Q.[ b ∷ [] ]

unit : Carrier
unit = basis (power zero)

private
  d-basis : Basis → Maybe Basis
  d-basis (power j) = nothing
  d-basis (mixed j) = just (power (suc j))

  h-basis : Basis → Maybe Basis
  h-basis (power zero) = nothing
  h-basis (power (suc j)) = just (mixed j)
  h-basis (mixed j) = nothing

  p-basis : Basis → Maybe Basis
  p-basis (power zero) = just (power zero)
  p-basis (power (suc j)) = nothing
  p-basis (mixed j) = nothing

  ε-basis : Basis → Maybe Unit
  ε-basis (power zero) = just tt
  ε-basis (power (suc j)) = nothing
  ε-basis (mixed j) = nothing

  module D = Partial d-basis
  module H = Partial h-basis
  module P = Partial p-basis
  module E = Partial ε-basis
  module I = Partial (λ (_ : Unit) → just (power zero))

d h project : Carrier → Carrier
d = D.linear
h = H.linear
project = P.linear

augmentation : Carrier → F₂ Unit
augmentation = E.linear

unit-inclusion : F₂ Unit → Carrier
unit-inclusion = I.linear

d-add : (v w : Carrier) → d (v +C w) ≡ d v +C d w
d-add = D.add

h-add : (v w : Carrier) → h (v +C w) ≡ h v +C h w
h-add = H.add

project-add : (v w : Carrier) → project (v +C w) ≡ project v +C project w
project-add = P.add

private
  free-ext : (f g : Carrier → Carrier)
    → f zeroC ≡ zeroC → g zeroC ≡ zeroC
    → ((v w : Carrier) → f (v +C w) ≡ f v +C f w)
    → ((v w : Carrier) → g (v +C w) ≡ g v +C g w)
    → ((b : Basis) → f (basis b) ≡ g (basis b))
    → (v : Carrier) → f v ≡ g v
  free-ext f g f₀ g₀ f+ g+ fb = Q.elimProp (λ _ → Q.squash/ _ _) on-list
    where
    on-list : (xs : List Basis) → f Q.[ xs ] ≡ g Q.[ xs ]
    on-list [] = f₀ ∙ sym g₀
    on-list (x ∷ xs) = f+ (basis x) Q.[ xs ]
      ∙ cong₂ _+C_ (fb x) (on-list xs)
      ∙ sym (g+ (basis x) Q.[ xs ])

  comm : (v w : Carrier) → v +C w ≡ w +C v
  comm v w = V.sum-zero (v +C w) (w +C v)
    (V.assoc v w (w +C v)
    ∙ cong (v +C_) (sym (V.assoc w w v))
    ∙ cong (λ z → v +C (z +C v)) (V.double w)
    ∙ V.double v)

  interchange : (a b c e : Carrier)
    → (a +C b) +C (c +C e) ≡ (a +C c) +C (b +C e)
  interchange a b c e = V.assoc a b (c +C e)
    ∙ cong (a +C_) (sym (V.assoc b c e))
    ∙ cong (λ z → a +C (z +C e)) (comm b c)
    ∙ cong (a +C_) (V.assoc c b e)
    ∙ sym (V.assoc a c (b +C e))

  dd-basis : (b : Basis) → d (d (basis b)) ≡ zeroC
  dd-basis (power j) = refl
  dd-basis (mixed j) = refl

  hh-basis : (b : Basis) → h (h (basis b)) ≡ zeroC
  hh-basis (power zero) = refl
  hh-basis (power (suc j)) = refl
  hh-basis (mixed j) = refl

d-squared : (v : Carrier) → d (d v) ≡ zeroC
d-squared = free-ext (λ v → d (d v)) (λ _ → zeroC) refl refl
  (λ v w → cong d (d-add v w) ∙ d-add (d v) (d w))
  (λ _ _ → refl) dd-basis

h-squared : (v : Carrier) → h (h v) ≡ zeroC
h-squared = free-ext (λ v → h (h v)) (λ _ → zeroC) refl refl
  (λ v w → cong h (h-add v w) ∙ h-add (h v) (h w))
  (λ _ _ → refl) hh-basis

private
  projection-factor-basis : (b : Basis)
    → project (basis b) ≡ unit-inclusion (augmentation (basis b))
  projection-factor-basis (power zero) = refl
  projection-factor-basis (power (suc j)) = refl
  projection-factor-basis (mixed j) = refl

unit-projection : (v : Carrier)
  → project v ≡ unit-inclusion (augmentation v)
unit-projection = free-ext project (λ v → unit-inclusion (augmentation v))
  refl refl project-add
  (λ v w → cong unit-inclusion (E.add v w)
    ∙ I.add (augmentation v) (augmentation w))
  projection-factor-basis

-- The unit inclusion and augmentation are actual chain maps to/from
-- the constant complex.  No quotient-homology API is needed for these laws.
augmentation-unit : (c : F₂ Unit) → augmentation (unit-inclusion c) ≡ c
augmentation-unit = Q.elimProp (λ _ → Q.squash/ _ _) on-list
  where
  on-list : (xs : List Unit) → augmentation (unit-inclusion Q.[ xs ]) ≡ Q.[ xs ]
  on-list [] = refl
  on-list (tt ∷ xs) = cong (Scalars.prepend tt) (on-list xs)

d-unit : (c : F₂ Unit) → d (unit-inclusion c) ≡ zeroC
d-unit = Q.elimProp (λ _ → Q.squash/ _ _) on-list
  where
  on-list : (xs : List Unit) → d (unit-inclusion Q.[ xs ]) ≡ zeroC
  on-list [] = refl
  on-list (tt ∷ xs) = on-list xs

augmentation-d : (v : Carrier) → augmentation (d v) ≡ Scalars.zeroF
augmentation-d = Q.elimProp (λ _ → Q.squash/ _ _) on-list
  where
  on-list : (xs : List Basis) → augmentation (d Q.[ xs ]) ≡ Scalars.zeroF
  on-list [] = refl
  on-list (power j ∷ xs) = on-list xs
  on-list (mixed j ∷ xs) = on-list xs

project-d : (v : Carrier) → project (d v) ≡ zeroC
project-d v = unit-projection (d v) ∙ cong unit-inclusion (augmentation-d v)

project-idempotent : (v : Carrier) → project (project v) ≡ project v
project-idempotent v = unit-projection (project v)
  ∙ cong (λ z → unit-inclusion (augmentation z)) (unit-projection v)
  ∙ cong unit-inclusion (augmentation-unit (augmentation v))
  ∙ sym (unit-projection v)

private
  lhs rhs : Carrier → Carrier
  lhs v = d (h v) +C h (d v)
  rhs v = v +C project v

  lhs-add : (v w : Carrier) → lhs (v +C w) ≡ lhs v +C lhs w
  lhs-add v w = cong₂ _+C_
    (cong d (h-add v w) ∙ d-add (h v) (h w))
    (cong h (d-add v w) ∙ h-add (d v) (d w))
    ∙ interchange (d (h v)) (d (h w)) (h (d v)) (h (d w))

  rhs-add : (v w : Carrier) → rhs (v +C w) ≡ rhs v +C rhs w
  rhs-add v w = cong ((v +C w) +C_) (project-add v w)
    ∙ interchange v w (project v) (project w)

  contraction-basis : (b : Basis) → lhs (basis b) ≡ rhs (basis b)
  contraction-basis (power zero) = sym (V.double unit)
  contraction-basis (power (suc j)) = refl
  contraction-basis (mixed j) = refl

-- In characteristic two, id minus the unit projection is id plus it.
contraction : (v : Carrier) → d (h v) +C h (d v) ≡ v +C project v
contraction = free-ext lhs rhs refl refl lhs-add rhs-add contraction-basis

-- A cycle is homologous to its actual constant coefficient.
cycle-normalization : (v : Carrier) → d v ≡ zeroC
  → d (h v) ≡ v +C project v
cycle-normalization v closed = sym (V.runit (d (h v)))
  ∙ cong (d (h v) +C_) (sym (cong h closed))
  ∙ contraction v

reduced-cycle-boundary : (v : Carrier) → d v ≡ zeroC
  → project v ≡ zeroC → v ≡ d (h v)
reduced-cycle-boundary v closed reduced = sym (V.runit v)
  ∙ cong (v +C_) (sym reduced)
  ∙ sym (cycle-normalization v closed)
