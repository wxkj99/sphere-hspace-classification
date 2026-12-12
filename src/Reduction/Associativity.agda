{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}

module Reduction.Associativity where

open import Cubical.Foundations.Prelude
  using (Type; Path; _≡_; refl; cong; sym; _∙_; subst)
open import Cubical.HITs.Join.Base using (inl; inr; push)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)

open import Quaternion.Instance
  using (K2; conjK; S³'; _⋆_; Assoc; µ-lUnit; µ-rUnit)
import Reduction.JoinRetract

module R = Reduction.JoinRetract
  (Path K2 (0ₖ 2) (0ₖ 2))
  (Path K2 (conjK (0ₖ 2)) (0ₖ 2))
  refl refl

leftBracket rightBracket : S³' → S³' → S³' → S³'
leftBracket x y z = (x ⋆ y) ⋆ z
rightBracket x y z = x ⋆ (y ⋆ z)

TotalAssoc : Type
TotalAssoc = (x y z : S³') → Assoc x y z

ReducedAssoc : Type
ReducedAssoc = (u v w : R.T)
  → Assoc (R.toJoin u) (R.toJoin v) (R.toJoin w)

restrict : TotalAssoc → ReducedAssoc
restrict total u v w = total (R.toJoin u) (R.toJoin v) (R.toJoin w)

-- Conditional assembly only: no inhabitant of ReducedAssoc is supplied.
assemble : ReducedAssoc → TotalAssoc
assemble = R.extendHom₃ leftBracket rightBracket

-- Individual pole families from the unit laws (paper 03).
-- No intersection coherence or meridian cases are asserted.
e j : S³'
e = inl refl
j = inr refl

τ : e ≡ j
τ = push refl refl

assoc-unit-left : (y z : S³') → Assoc e y z
assoc-unit-left y z =
  cong (λ t → t ⋆ z) (µ-lUnit y) ∙ sym (µ-lUnit (y ⋆ z))

assoc-unit-mid : (x z : S³') → Assoc x e z
assoc-unit-mid x z =
  cong (λ t → t ⋆ z) (µ-rUnit x) ∙ cong (λ t → x ⋆ t) (sym (µ-lUnit z))

assoc-unit-right : (x y : S³') → Assoc x y e
assoc-unit-right x y =
  µ-rUnit (x ⋆ y) ∙ cong (λ t → x ⋆ t) (sym (µ-rUnit y))

assoc-j-left : (y z : S³') → Assoc j y z
assoc-j-left y z = subst (λ t → Assoc t y z) τ (assoc-unit-left y z)

assoc-j-mid : (x z : S³') → Assoc x j z
assoc-j-mid x z = subst (λ t → Assoc x t z) τ (assoc-unit-mid x z)

assoc-j-right : (x y : S³') → Assoc x y j
assoc-j-right x y = subst (λ t → Assoc x y t) τ (assoc-unit-right x y)
