{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLayerProductFaithfulness where

-- The product detector is instantiated on the ACTUAL adjacent mapping
-- layers and their specified normalized EM coordinates. A uniform
-- family of lowest-coefficient equalities therefore gives equality of
-- the original section-fiber pairing maps, before any section pi group
-- is taken.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω≃∙)
open import Cubical.Tactics.NatSolver
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionBorelSmashProductFaithfulness as Faithfulness
import Hopf.StableRecognitionBorelSmashProductTransfer as Transfer

module At (A : Type) (n j q r : ℕ) where
  private
    k = suc (suc n)
    degree = Mapping.height k j
    C = Cohomology.coHomGr q ℤ/2 A
    D = Cohomology.coHomGr r ℤ/2 A
    E = Cohomology.coHomGr (q +' r) ℤ/2 A
    module NX = Normalization.MappingLayer A n q
    module NY = Normalization.MappingLayer A j r
    module NZ = Normalization.MappingLayer A (suc degree) (q +' r)

  left-stage right-stage target-stage : ℕ
  left-stage = suc (suc (suc n))
  right-stage = suc (suc (suc j))
  target-stage = suc (suc (suc (suc degree)))

  left-offset right-offset target-offset : ℕ
  left-offset = Mapping.height left-stage q
  right-offset = Mapping.height right-stage r
  target-offset = Mapping.height target-stage (q +' r)

  private
    module XTower = Tower.At (Mapping.Mapping A left-offset)
    module YTower = Tower.At (Mapping.Mapping A right-offset)
    module ZTower = Tower.At (Mapping.Mapping A target-offset)

  left-upper left-lower right-upper right-lower target-upper target-lower : Pointed₀
  left-upper = XTower.space∙ (suc left-stage)
  left-lower = XTower.space∙ left-stage
  right-upper = YTower.space∙ (suc right-stage)
  right-lower = YTower.space∙ right-stage
  target-upper = ZTower.space∙ (suc target-stage)
  target-lower = ZTower.space∙ target-stage

  left-arrow : left-upper →∙ left-lower
  left-arrow = XTower.transition∙ left-stage

  right-arrow : right-upper →∙ right-lower
  right-arrow = YTower.transition∙ right-stage

  target-arrow : target-upper →∙ target-lower
  target-arrow = ZTower.transition∙ target-stage

  X Y Target : Pointed₀
  X = fiber∙ left-arrow
  Y = fiber∙ right-arrow
  Target = fiber∙ target-arrow

  private
    module F = Faithfulness.At C D E n j

  left-coordinate : F.X ≃∙ X
  left-coordinate = invEquiv∙ NX.layer-to-EM

  right-coordinate : F.Y ≃∙ Y
  right-coordinate = invEquiv∙ NY.layer-to-EM

  target-coordinate : Ω Target ≃∙ F.Z
  target-coordinate = compEquiv∙ (Ω≃∙ NZ.layer-to-EM)
    (Sections.em-step E (suc (suc degree)))

  private
    module T = Transfer.At C D E n j X Y (Ω Target)
      left-coordinate right-coordinate target-coordinate

  SameProduct : (μ ν : X ⋀∙ Y →∙ Ω Target) → Type
  SameProduct = T.SameProduct

  opaque
    faithful : (μ ν : X ⋀∙ Y →∙ Ω Target) → SameProduct μ ν → μ ≡ ν
    faithful μ ν = T.Compare.faithful μ ν

  stage-add : left-stage + right-stage ≡ target-stage
  stage-add = first ∙ cong (4 +_) (sym (Mapping.height-sum k j))
    where
    first : left-stage + right-stage ≡ 4 + (k + j)
    first = solveℕ!

  offset-add : left-offset + right-offset ≡ target-offset
  offset-add = cong₂ _+_ (Mapping.height-sum left-stage q) (Mapping.height-sum right-stage r)
    ∙ regroup
    ∙ cong₂ _+_ stage-add (sym (+'≡+ q r))
    ∙ sym (Mapping.height-sum target-stage (q +' r))
    where
    regroup : (left-stage + q) + (right-stage + r) ≡ (left-stage + right-stage) + (q + r)
    regroup = solveℕ!

module Family (B : Type) (F : B → Type) (n j q r : ℕ) where
  private
    module A (b : B) = At (F b) n j q r
    X₁ = A.left-upper
    X₀ = A.left-lower
    Y₁ = A.right-upper
    Y₀ = A.right-lower
    Z₁ = A.target-upper
    Z₀ = A.target-lower
    module X = Dependent.Map B X₁ X₀ A.left-arrow
    module Y = Dependent.Map B Y₁ Y₀ A.right-arrow
    module Z = Dependent.Map B Z₁ Z₀ A.target-arrow

  Pairings : Type
  Pairings = (b : B) → A.X b ⋀∙ A.Y b →∙ Ω (A.Target b)

  section-pairing : Pairings → fiber∙ X.sections ⋀∙ fiber∙ Y.sections →∙ Ω (fiber∙ Z.sections)
  section-pairing = Dependent.Pairing.pairing B X₁ X₀ Y₁ Y₀ Z₁ Z₀
    A.left-arrow A.right-arrow A.target-arrow

  opaque
    family-equality : (μ ν : Pairings) → ((b : B) → A.SameProduct b (μ b) (ν b)) → μ ≡ ν
    family-equality μ ν same = funExt λ b → A.faithful b (μ b) (ν b) (same b)

    sections-equality : (μ ν : Pairings) → ((b : B) → A.SameProduct b (μ b) (ν b))
      → section-pairing μ ≡ section-pairing ν
    sections-equality μ ν same = cong section-pairing (family-equality μ ν same)
