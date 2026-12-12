{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelAdjacentSectionComparison where

-- The P0 adjacent short pairing, followed by the SAME complete target
-- (offset,stage) path, is the original section pairing whose cup
-- normalization was proved in BorelActualSectionCup.  This identifies
-- the maps before taking pi, not just their pointwise coefficients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadAdjacentCanonicalPairing as Adjacent
import Hopf.StableRecognitionBorelAdjacentSectionNative as Native
import Hopf.StableRecognitionBorelCanonicalAdjacent as Pointwise
import Hopf.StableRecognitionBorelLayerProductFaithfulness as Layers
import Hopf.StableRecognitionBorelActualSectionCup as Actual
import Hopf.StableRecognitionBorelPointedFamilyTransport as Carry
import Hopf.StableRecognitionDependentFiberFamilyPath as FamilyPath
import Hopf.StableRecognitionDependentFiberPairingNaturality as Natural

module At (B : Type) (F : B → Type) (n₀ j₀ q r n m : ℕ) where
  private
    a = 3 + n₀
    b = 3 + j₀
    M = Mapping.height a q
    N = Mapping.height b r
    module A = Adjacent.At B F M N (2 + n₀) (2 + j₀) 0 n m
    module P = Native.At B F M N (2 + n₀) (2 + j₀) n m
    module L = Layers.At B n₀ j₀ q r

  Parameter : Type
  Parameter = ℕ × ℕ

  private
    upper lower-space : Parameter → B → Pointed₀
    upper (offset , stage) z = Tower.At.space∙ (Mapping.Mapping (F z) offset) (suc stage)
    lower-space (offset , stage) z = Tower.At.space∙ (Mapping.Mapping (F z) offset) stage

    arrow : (t : Parameter) (z : B) → upper t z →∙ lower-space t z
    arrow (offset , stage) z = Tower.At.transition∙ (Mapping.Mapping (F z) offset) stage

    module Target = FamilyPath.At B Parameter upper lower-space arrow

  target-parameters : Path Parameter (M + N , a + b) (L.target-offset , L.target-stage)
  target-parameters i = L.offset-add i , L.stage-add i

  target-layer-map : A.Z.R.R.Actual.F.target-fiber
    →∙ Target.Layer (L.target-offset , L.target-stage)
  target-layer-map = Carry.carry (cong Target.Layer target-parameters)

  private
    module T = Natural.FiberMap B (upper (M + N , a + b)) (lower-space (M + N , a + b))
      (upper (L.target-offset , L.target-stage)) (lower-space (L.target-offset , L.target-stage))
      (arrow (M + N , a + b)) (arrow (L.target-offset , L.target-stage))
      (Target.pointwise target-parameters)
    module E = Natural.Loops B (upper (L.target-offset , L.target-stage))
      (lower-space (L.target-offset , L.target-stage)) (arrow (L.target-offset , L.target-stage))

    assemble-target : Ω→ T.section-map ∘∙ P.original
      ≡ Actual.At.original B F n₀ j₀ q r
    assemble-target = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ x y → E.ext _ _ λ z →
      T.loop-value (fst P.original (inr (x , y))) z

  opaque
    comparison : Ω→ target-layer-map ∘∙ A.short-pairing
      ≡ Actual.At.original B F n₀ j₀ q r
    comparison = cong (Ω→ target-layer-map ∘∙_) P.comparison
      ∙ cong (λ h → Ω→ h ∘∙ P.original) (sym (Target.forward target-parameters))
      ∙ assemble-target
