{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadSectionArmFactorization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_; ⋀→∙Homogeneous≡)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionDependentFiberAction as Action
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadLongUpperCorner as Upper
import Hopf.StableRecognitionWhiteheadUpperBoundary as PointBoundary
import Hopf.StableRecognitionWhiteheadSectionBoundary as Boundary
import Hopf.StableRecognitionWhiteheadArmFactorization as Factor

-- The two factorizations are actual pointed-map equalities on the
-- section spaces.  They retain the original relative source and the
-- original common μ₁₁; neither side is defined only after truncation.
module At (B : Type) (F : B → Type) (M N a v u : ℕ)
  (range : 3 ≤ a + suc v) where
  private
    b = suc v
    t = suc u
    module C (z : B) = Cube.At (F z) M N a b t
    module U (z : B) = Upper.At (F z) M N a b t
    module P (z : B) = PointBoundary.At (F z) M N a v u range
    module Q (z : B) = Factor.At (F z) M N a v u range
    module R = Boundary.At B F M N a v u range
    module X = Sections.Layer B F M a t
    module Y = Sections.Layer B F N b t
    module EX = Dependent.Map B X.upper X.lower-stage X.transition
    module EY = Dependent.Map B Y.upper Y.lower-stage Y.transition
    module Z = Dependent.Map B (λ z → U.upper-space z) (λ z → C.C₁ z)
      (λ z → U.r z)
    module A = Action.At B (λ z → U.upper-space z) (λ z → typ (C.C₁ z))
      (λ z → fst (U.r z))

  Domain Target LeftInput RightInput : Pointed₀
  Domain = R.Domain
  Target = R.Target
  LeftInput = Πᵘ∙ B X.upper ⋀∙ Y.layer
  RightInput = X.layer ⋀∙ Πᵘ∙ B Y.upper

  private
    left-evaluate : (z : B) → LeftInput →∙ Q.left-high z ⋀∙ Q.right-layer z
    left-evaluate z = (λ h → h z) ⋀∙→refl fst (EY.evaluate z)

    right-evaluate : (z : B) → RightInput →∙ Q.left-layer z ⋀∙ Q.right-high z
    right-evaluate z = fst (EX.evaluate z) ⋀∙→refl (λ h → h z)

    module LM = A.Maps LeftInput
    module RM = A.Maps RightInput

  left-one : LeftInput →∙ Target
  left-one = LM.assemble (λ z → Q.left-one z ∘∙ left-evaluate z)

  right-one : RightInput →∙ Target
  right-one = RM.assemble (λ z → Q.right-one z ∘∙ right-evaluate z)

  left-inclusion : Domain →∙ LeftInput
  left-inclusion = fst ⋀∙→refl idfun (typ Y.layer)

  right-inclusion : Domain →∙ RightInput
  right-inclusion = idfun (typ X.layer) ⋀∙→refl fst

  private
    homogeneous : isHomogeneous Target
    homogeneous = A.homogeneous P.homogeneous

  left-factorization : R.left-arm ≡ left-one ∘∙ left-inclusion
  left-factorization = ⋀→∙Homogeneous≡ homogeneous λ x y →
    cong (Iso.inv Z.pointwiseIso) (funExt λ z →
      cong (λ h → fst h (inr (fst (EX.evaluate z) x , fst (EY.evaluate z) y)))
        (Q.left-factorization z))

  right-factorization : R.right-arm ≡ right-one ∘∙ right-inclusion
  right-factorization = ⋀→∙Homogeneous≡ homogeneous λ x y →
    cong (Iso.inv Z.pointwiseIso) (funExt λ z →
      cong (λ h → fst h (inr (fst (EX.evaluate z) x , fst (EY.evaluate z) y)))
        (Q.right-factorization z))
