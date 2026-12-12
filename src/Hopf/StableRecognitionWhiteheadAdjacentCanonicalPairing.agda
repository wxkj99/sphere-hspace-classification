{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadAdjacentCanonicalPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πHom)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionLongRelativeCycles using (LongDiagram)
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionWhiteheadSectionCanonicalRestriction as Restriction
import Hopf.StableRecognitionWhiteheadOneSidedSectionRestriction as Canonical
import Hopf.StableRecognitionRelativeRestrictionCoordinates as Coordinates
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativePairingNaturality as Natural

import Hopf.StableRecognitionWhiteheadAdjacentCoordinates as Adjacent

-- The short product is on the literal ADJACENT section fibers used by
-- the LES, not on a silently identified composite fiber at s=0.
-- The long product here is explicitly the one-sided canonical product
-- in the original long coordinates.  Comparison to the original
-- relative product is a separate theorem.
module At (B : Type) (F : B → Type) (M N w v s n m : ℕ) where
  a b degree : ℕ
  a = suc w
  b = suc v
  degree = suc (Height.height (suc (suc n)) m)

  module X = Adjacent.At B F M a s n
  module Y = Adjacent.At B F N b s m
  module Z = Adjacent.At B F (M + N) (a + b) s degree
  module S = Canonical.At B F M N w v s

  module C = Coordinates.At
    X.R.R.Actual.F.source-fiber Y.R.R.Actual.F.source-fiber Z.R.R.Actual.F.source-fiber
    X.R.R.Actual.F.target-fiber Y.R.R.Actual.F.target-fiber Z.R.R.Actual.F.target-fiber
    S.XL.layer S.YL.layer S.ZL.layer S.XS.layer S.YS.layer S.ZS.layer
    X.R.R.long-fiber-equivalence Y.R.R.long-fiber-equivalence Z.R.R.long-fiber-equivalence
    X.short-coordinate Y.short-coordinate Z.short-coordinate
    X.R.R.Actual.F.pointed-map Y.R.R.Actual.F.pointed-map Z.R.R.Actual.F.pointed-map
    S.left-restrict S.right-restrict S.target-restrict
    S.long-pairing S.short-pairing S.compatibility
    X.restriction-square Y.restriction-square Z.restriction-square Z.adjacent-homogeneous

  open C public using (long-pairing; short-pairing; restriction)

  module Long = Integral.At X.R.R.Actual.F.source-fiber Y.R.R.Actual.F.source-fiber
    Z.R.R.Actual.F.source-fiber long-pairing n m
  module Short = Integral.At X.R.R.Actual.F.target-fiber Y.R.R.Actual.F.target-fiber
    Z.R.R.Actual.F.target-fiber short-pairing n m
  module ProductNatural = Natural.At X.R.R.Actual.F.source-fiber Y.R.R.Actual.F.source-fiber
    Z.R.R.Actual.F.source-fiber X.R.R.Actual.F.target-fiber Y.R.R.Actual.F.target-fiber
    Z.R.R.Actual.F.target-fiber X.R.R.Actual.F.pointed-map Y.R.R.Actual.F.pointed-map
    Z.R.R.Actual.F.pointed-map long-pairing short-pairing restriction n m

  short-bilinear : Bilinear (LongDiagram.E X.R.R.diagram) (LongDiagram.E Y.R.R.diagram)
    (LongDiagram.E Z.R.R.diagram)
  short-bilinear = Short.bilinear

  on-product : (x : fst (LongDiagram.L X.R.R.diagram))
    (y : fst (LongDiagram.L Y.R.R.diagram))
    → fst (LongDiagram.restrict Z.R.R.diagram) (Long.product x y)
      ≡ Short.product (fst (LongDiagram.restrict X.R.R.diagram) x)
        (fst (LongDiagram.restrict Y.R.R.diagram) y)
  on-product = ProductNatural.product
