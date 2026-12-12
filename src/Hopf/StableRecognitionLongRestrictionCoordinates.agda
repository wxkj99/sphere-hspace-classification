{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLongRestrictionCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (≤SumRight; suc-≤-suc)
open import Cubical.Homotopy.Group.Base using (π; πHom)
import Hopf.StableRecognitionWhiteheadCoverMaps as Covers
import Hopf.StableRecognitionWhiteheadLongRestriction as Restriction
import Hopf.StableRecognitionLongRelativeCycles as Cycles

module Sections (B : Type) (F : B → Type) (M a s n : ℕ) where
  module R = Restriction.Sections B F M a s n
  module C = Covers.Sections B F M

  upper-is-cover : (R.upper , refl)
    ≡ C.map (suc a) (suc (s + a))
      (suc-≤-suc (≤SumRight {n = a} {k = s}))
  upper-is-cover = refl

  long-is-cover : R.canonical-long
    ≡ C.map a (suc (s + a)) (≤SumRight {n = a} {k = suc s})
  long-is-cover = refl

  -- This is the exact transition occurring in the true LES cycle
  -- criterion, including its selected basepoints and homotopy degree.
  transition-value : (x : π (suc (suc n)) (C.stage (suc (s + a))))
    → fst (Cycles.LongDiagram.transition R.diagram) x
      ≡ fst (πHom (suc n)
        (C.map (suc a) (suc (s + a))
          (suc-≤-suc (≤SumRight {n = a} {k = s})))) x
  transition-value x = refl
