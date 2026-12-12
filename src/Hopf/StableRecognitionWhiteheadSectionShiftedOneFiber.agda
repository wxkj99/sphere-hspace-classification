{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadSectionShiftedOneFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLongLifting as Long
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionDependentFiberAssemblyTransport as Assembly
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadSectionArmFactorization as Arms
import Hopf.StableRecognitionWhiteheadShiftedOneFiber as Pointwise
import Hopf.StableRecognitionWhiteheadSectionOneFiber as Low
import Hopf.StableRecognitionWhiteheadOneFiberLow as PointLow

-- The two actual arms use one common upper corner.  Their pointwise
-- comparison is transported with its entire target degree, and only
-- then assembled into a path of full section maps.  No equality of
-- pointwise homotopy classes is used here.
module At (B : Type) (F : B → Type) (M N w v u : ℕ)
  (range : 3 ≤ suc w + suc v) where
  a b t c : ℕ
  a = suc w
  b = suc v
  t = suc u
  c = a + b

  private
    module A = Arms.At B F M N a v u range
    module X = Sections.Layer B F M a t
    module Y = Sections.Layer B F N b t
    module EX = Dependent.Map B X.upper X.lower-stage X.transition
    module EY = Dependent.Map B Y.upper Y.lower-stage Y.transition
    module P (z : B) = Pointwise.At (F z) M N w v u range
    module L = Low.At B F M N (u + a) v u
    module R = Low.At B F M N w (u + b) u
    module PL (z : B) = PointLow.At (F z) M N (t + a) v u
    module PR (z : B) = PointLow.Second (F z) M N w (t + b) u

    upper-stage lower-stage : ℕ → B → Pointed₀
    upper-stage h z = Tower.At.space∙ (Mapping.Mapping (F z) (M + N)) (t + h)
    lower-stage h z = Tower.At.space∙ (Mapping.Mapping (F z) (M + N)) h

    down : (h : ℕ) (z : B) → upper-stage h z →∙ lower-stage h z
    down h z = Long.At.strict-down (Mapping.Mapping (F z) (M + N))
      (Mapping.Mapping (F z) (M + N)) h t

    module E = Assembly.At B upper-stage lower-stage down

  LeftInput RightInput Target : Pointed₀
  LeftInput = A.LeftInput
  RightInput = A.RightInput
  Target = A.Target

  target-at : ℕ → Pointed₀
  target-at = E.target

  left-degree : (t + a) + b ≡ t + c
  left-degree = sym (+-assoc t a b)

  right-degree : a + (t + b) ≡ t + c
  right-degree = +-assoc a t b ∙ cong (_+ b) (+-comm a t) ∙ left-degree

  left-one : LeftInput →∙ Target
  left-one = A.left-one

  right-one : RightInput →∙ Target
  right-one = A.right-one

  shifted-left : LeftInput →∙ target-at ((t + a) + b)
  shifted-left = L.left-low

  shifted-right : RightInput →∙ target-at (a + (t + b))
  shifted-right = R.right-low

  private
    left-evaluate : (z : B) → LeftInput →∙ PL.Lower z ⋀∙ PL.Layer z
    left-evaluate z = (λ h → h z) ⋀∙→refl fst (EY.evaluate z)

    right-evaluate : (z : B) → RightInput →∙ PR.Layer z ⋀∙ PR.Lower z
    right-evaluate z = fst (EX.evaluate z) ⋀∙→refl (λ h → h z)

  opaque
    left : left-one
      ≡ subst (λ h → LeftInput →∙ target-at h) left-degree shifted-left
    left = cong (E.assemble (t + c) LeftInput) (funExt λ z →
        cong (_∘∙ left-evaluate z) (P.left z)
        ∙ Pointwise.precompose-subst (λ h → fiber∙ (down h z))
          (PL.Lower z ⋀∙ PL.Layer z) LeftInput left-degree (PL.low z) (left-evaluate z))
      ∙ E.cast left-degree LeftInput (λ z → PL.low z ∘∙ left-evaluate z)

    right : right-one
      ≡ subst (λ h → RightInput →∙ target-at h) right-degree shifted-right
    right = cong (E.assemble (t + c) RightInput) (funExt λ z →
        cong (_∘∙ right-evaluate z) (P.right z)
        ∙ Pointwise.precompose-subst (λ h → fiber∙ (down h z))
          (PR.Layer z ⋀∙ PR.Lower z) RightInput right-degree (PR.low z) (right-evaluate z))
      ∙ E.cast right-degree RightInput (λ z → PR.low z ∘∙ right-evaluate z)
