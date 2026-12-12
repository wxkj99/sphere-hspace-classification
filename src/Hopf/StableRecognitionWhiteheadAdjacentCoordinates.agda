{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadAdjacentCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionWhiteheadSectionCanonicalRestriction as Restriction

module At (B : Type) (F : B → Type) (M a s n : ℕ) where
  module R = Restriction.At B F M a s n

  short-coordinate : R.S.layer ≃∙ R.R.Actual.F.target-fiber
  short-coordinate = Square.pointed-path-equivalence (cong fiber∙ R.short-path)

  canonical-homogeneous : isHomogeneous R.S.layer
  canonical-homogeneous = subst isHomogeneous
    (sym (ua∙ (fst R.S.pointwise) (snd R.S.pointwise)))
    (isHomogeneousPi (λ b → R.P.S.homogeneous b))

  adjacent-homogeneous : isHomogeneous R.R.Actual.F.target-fiber
  adjacent-homogeneous = subst isHomogeneous (cong fiber∙ R.short-path) canonical-homogeneous

  restriction-square : R.map ∘∙ ≃∙map R.R.long-fiber-equivalence
    ≡ ≃∙map (invEquiv∙ short-coordinate) ∘∙ R.R.Actual.F.pointed-map
  restriction-square = →∙Homogeneous≡ canonical-homogeneous (funExt λ x →
    R.coordinate-value (fst (≃∙map R.R.long-fiber-equivalence) x)
    ∙ cong (λ y → fst R.inverse-short (fst R.R.Actual.F.pointed-map y))
      (retEq (fst R.R.long-fiber-equivalence) x))

