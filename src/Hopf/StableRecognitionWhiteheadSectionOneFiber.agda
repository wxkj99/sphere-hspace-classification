{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadSectionOneFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀∙_; _⋀→∙_; _⋀∙→refl_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionDependentFiberPairingNaturality as Natural
import Hopf.StableRecognitionDependentFiberAction as Action
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadOneFiberLow as Low
import Hopf.StableRecognitionWhiteheadOneSidedRelative as Canonical
import Hopf.StableRecognitionWhiteheadOneSidedConnectInputs as Inputs
import Hopf.StableRecognitionWhiteheadActualFirstConnect as Original
import Hopf.StableRecognitionStrictSmashLoopEvaluation as Evaluation
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionSmashLoopSecond as Second
import Hopf.StableRecognitionLESBoundaryNaturality as Basic

-- Both low maps and both connecting-input diagrams are assembled as
-- complete pointed maps of the actual section fibers, before π.  The
-- right input retains the geometric inverse from the chosen original
-- relative product; the section spaces need not be connected.
module At (B : Type) (F : B → Type) (M N w v u : ℕ) where
  a b t : ℕ
  a = suc w
  b = suc v
  t = suc u

  module X = Sections.Layer B F M a t
  module Y = Sections.Layer B F N b t
  module Z = Sections.Layer B F (M + N) (a + b) t
  private
    module EX = Dependent.Map B X.upper X.lower-stage X.transition
    module EY = Dependent.Map B Y.upper Y.lower-stage Y.transition
    module EZ = Dependent.Map B Z.upper Z.lower-stage Z.transition
    module E = Natural.Loops B Z.upper Z.lower-stage Z.transition
    module C (z : B) = Cube.At (F z) M N a b t
    module L (z : B) = Low.At (F z) M N a v u
    module R (z : B) = Low.Second (F z) M N w b u
    module I (z : B) = Inputs.At (F z) M N w v u
    module P (z : B) = Canonical.First (F z) M N a v u
    module O = Sections.At B F M N a b t
    module D = Dependent.Pairing B X.upper X.lower-stage Y.upper Y.lower-stage
      Z.upper Z.lower-stage X.transition Y.transition Z.transition P.pairing
    module A = Action.At B Z.upper (λ z → typ (Z.lower-stage z))
      (λ z → fst (Z.transition z))

  LeftBase RightBase Target : Pointed₀
  LeftBase = Πᵘ∙ B X.lower-stage
  RightBase = Πᵘ∙ B Y.lower-stage
  Target = Z.layer

  homogeneous : isHomogeneous Target
  homogeneous = A.homogeneous C.TargetLayer.homogeneous

  private
    left-evaluate : (z : B) → LeftBase ⋀∙ Y.layer →∙ L.Lower z ⋀∙ L.Layer z
    left-evaluate z = (λ h → h z) ⋀∙→refl fst (EY.evaluate z)

    right-evaluate : (z : B) → X.layer ⋀∙ RightBase →∙ R.Layer z ⋀∙ R.Lower z
    right-evaluate z = fst (EX.evaluate z) ⋀∙→refl (λ h → h z)

    module LM = A.Maps (LeftBase ⋀∙ Y.layer)
    module RM = A.Maps (X.layer ⋀∙ RightBase)

  left-low : LeftBase ⋀∙ Y.layer →∙ Target
  left-low = LM.assemble (λ z → L.low z ∘∙ left-evaluate z)

  right-low : X.layer ⋀∙ RightBase →∙ Target
  right-low = RM.assemble (λ z → R.low z ∘∙ right-evaluate z)

  private
    module CX = Basic.Strict (typ (Πᵘ∙ B X.upper)) (typ LeftBase)
      (pt (Πᵘ∙ B X.upper)) (fst X.section-transition)
    module CY = Basic.Strict (typ (Πᵘ∙ B Y.upper)) (typ RightBase)
      (pt (Πᵘ∙ B Y.upper)) (fst Y.section-transition)

  left-connect : Ω LeftBase →∙ X.layer
  left-connect = CX.simple

  right-connect : Ω RightBase →∙ Y.layer
  right-connect = CY.simple

  left-basic : Basic.basic X.section-transition ≡ left-connect
  left-basic = CX.basic-normalization

  right-basic : Basic.basic Y.section-transition ≡ right-connect
  right-basic = CY.basic-normalization

  canonical original : X.layer ⋀∙ Y.layer →∙ Ω Target
  canonical = D.pairing
  original = O.pairing

  opaque
    original-comparison : original ≡ canonical
    original-comparison = cong
      (Dependent.Pairing.pairing B X.upper X.lower-stage Y.upper Y.lower-stage
        Z.upper Z.lower-stage X.transition Y.transition Z.transition)
      (funExt λ z → Original.At.comparison (F z) M N a v u)

  private
    module LE (z : B) = Evaluation.At LeftBase Y.layer Target
      (typ (L.Lower z)) (typ (L.Layer z)) (typ (L.Target z))
      (λ h → h z) (fst (EY.evaluate z)) (fst (EZ.evaluate z))
      left-low (L.low z) (C.TargetLayer.homogeneous z) (λ x y → refl)
    module RE (z : B) = Evaluation.At X.layer RightBase Target
      (typ (R.Layer z)) (typ (R.Lower z)) (typ (R.Target z))
      (fst (EX.evaluate z)) (λ h → h z) (fst (EZ.evaluate z))
      right-low (R.low z) (C.TargetLayer.homogeneous z) (λ x y → refl)

  opaque
    canonical-first : canonical ∘∙ (left-connect ⋀→∙ idfun∙ Y.layer)
      ≡ First.At.loop-first LeftBase Y.layer Target left-low
    canonical-first = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ p y →
      E.ext _ _ λ z →
        cong (λ h → fst h (inr ((λ i → p i z) , fst (EY.evaluate z) y))) (I.first z)
        ∙ sym (LE.first z p y)

    canonical-second : canonical ∘∙ (idfun∙ X.layer ⋀→∙ right-connect)
      ≡ Basic.inverse-loop Target ∘∙ Second.At.loop-second X.layer RightBase Target right-low
    canonical-second = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ x p →
      E.ext _ _ λ z →
        cong (λ h → fst h (inr (fst (EX.evaluate z) x , (λ i → p i z)))) (I.second z)
        ∙ cong sym (sym (RE.second z x p))

    original-first : original ∘∙ (left-connect ⋀→∙ idfun∙ Y.layer)
      ≡ First.At.loop-first LeftBase Y.layer Target left-low
    original-first = cong (_∘∙ (left-connect ⋀→∙ idfun∙ Y.layer)) original-comparison
      ∙ canonical-first

    original-second : original ∘∙ (idfun∙ X.layer ⋀→∙ right-connect)
      ≡ Basic.inverse-loop Target ∘∙ Second.At.loop-second X.layer RightBase Target right-low
    original-second = cong (_∘∙ (idfun∙ X.layer ⋀→∙ right-connect)) original-comparison
      ∙ canonical-second

    original-first-basic : original ∘∙ (Basic.basic X.section-transition ⋀→∙ idfun∙ Y.layer)
      ≡ First.At.loop-first LeftBase Y.layer Target left-low
    original-first-basic = cong (λ h → original ∘∙ (h ⋀→∙ idfun∙ Y.layer)) left-basic
      ∙ original-first

    original-second-basic : original ∘∙ (idfun∙ X.layer ⋀→∙ Basic.basic Y.section-transition)
      ≡ Basic.inverse-loop Target ∘∙ Second.At.loop-second X.layer RightBase Target right-low
    original-second-basic = cong (λ h → original ∘∙ (idfun∙ X.layer ⋀→∙ h)) right-basic
      ∙ original-second
