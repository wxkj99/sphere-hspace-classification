{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadLongIntegralPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionLongRelativeCycles using (LongDiagram)
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadLongRestriction as Restriction
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Integral

-- All three modules are precisely the actual long relative groups used
-- by the section LES.  The length is s+1, as in the page-cycle cover.
module Actual (B : Type) (F : B → Type) (M N a b s n m : ℕ) where

  degree : ℕ
  degree = suc (Height.height (suc (suc n)) m)

  private
    module X = Restriction.Sections B F M a s n
    module Y = Restriction.Sections B F N b s m
    module Z = Restriction.Sections B F (M + N) (a + b) s degree
    module S = Sections.At B F M N a b (suc s)

  left-space right-space target-space : Pointed₀
  left-space = fiber∙ X.Actual.F.source
  right-space = fiber∙ Y.Actual.F.source
  target-space = fiber∙ Z.Actual.F.source

  left-coordinate : left-space ≃∙ S.left-layer
  left-coordinate = X.long-fiber-equivalence

  right-coordinate : right-space ≃∙ S.right-layer
  right-coordinate = Y.long-fiber-equivalence

  target-coordinate : target-space ≃∙ S.target-layer
  target-coordinate = Z.long-fiber-equivalence

  -- Every map in this formula has already been constructed from the
  -- actual tower and cup product, including the long-fiber comparison.
  pairing : left-space ⋀∙ right-space →∙ Ω target-space
  pairing = Ω→ (≃∙map (invEquiv∙ target-coordinate)) ∘∙
    (S.pairing ∘∙ (≃∙map left-coordinate ⋀→∙ ≃∙map right-coordinate))

  private
    module P = Integral.At left-space right-space target-space pairing n m

  bilinear : Bilinear (LongDiagram.L X.diagram) (LongDiagram.L Y.diagram)
    (LongDiagram.L Z.diagram)
  bilinear = P.bilinear
