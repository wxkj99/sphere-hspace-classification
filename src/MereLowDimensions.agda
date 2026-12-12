{-# OPTIONS --safe --cubical --guardedness #-}

module MereLowDimensions where

-- Actual structures at the canonical points of S0, S1 and S3.
-- S3 is constructed by doubling the library circle H-space; it does not
-- depend on the large S3 delooping or an associativity obstruction proof.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Foundations.Pointed using (ua∙)
open import Cubical.Data.Bool using (true; false; not; _⊕_)
open import Cubical.HITs.Join using (join; inl)
open import Cubical.HITs.S1
  using (S¹; base; _·_; rotIsEquiv)
open import Cubical.HITs.Sn using (S₊∙; sphereToPropElim)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (S¹IsoSuspBool)
open import Cubical.Homotopy.HSpace
  using (HSpace; HSp; AssocHSpace; S1-HSpace; S1-AssocHSpace)
open import Octonion.Double using (module Double; USusp)

witness-0 : HSpace (S₊∙ 0)
witness-0 = HSp (λ x y → not x ⊕ y) (λ _ → refl)
  (λ { true → refl ; false → refl }) refl

witness-1 : HSpace (S₊∙ 1)
witness-1 = S1-HSpace

private
  circle-right : (a : S¹) → isEquiv (λ x → x · a)
  circle-right = sphereToPropElim 0 (λ _ → isPropIsEquiv _)
    (subst isEquiv (sym (funExt (HSpace.μᵣ S1-HSpace))) (idIsEquiv S¹))

  module CircleDouble = Double S¹ base _·_
    (HSpace.μₗ S1-HSpace) (HSpace.μᵣ S1-HSpace)
    (AssocHSpace.μ-assoc S1-AssocHSpace)
    rotIsEquiv circle-right
    (USusp base (isoToEquiv (invIso S¹IsoSuspBool)) refl refl)

witness-3 : HSpace (S₊∙ 3)
witness-3 = subst HSpace
  (ua∙ {A = join S¹ S¹ , inl base} {B = S₊∙ 3}
    (isoToEquiv (IsoSphereJoin 1 1)) refl)
  CircleDouble.HSpace₇
