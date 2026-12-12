{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDependentFiberFamilyPath where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionDependentFiberPairingNaturality as Natural
import Hopf.StableRecognitionBorelPointedFamilyTransport as Carry

-- A path may change both pointed spaces and their arrow.  The exact
-- fibre coordinate commutes with sections along that whole path.
module At (B I : Type) (X₁ X₀ : I → B → Pointed₀)
  (f : (t : I) (b : B) → X₁ t b →∙ X₀ t b) where
  Layer : I → Pointed₀
  Layer t = fiber∙ (Dependent.Map.sections B (X₁ t) (X₀ t) (f t))

  pointwise : {t u : I} → t ≡ u → (b : B) → fiber∙ (f t b) →∙ fiber∙ (f u b)
  pointwise p b = Carry.carry (cong (λ t → fiber∙ (f t b)) p)

  assembled : {t u : I} → t ≡ u → Layer t →∙ Layer u
  assembled {t} {u} p = Natural.FiberMap.section-map B (X₁ t) (X₀ t) (X₁ u) (X₀ u)
    (f t) (f u) (pointwise p)

  forward : {t u : I} (p : t ≡ u) → assembled p ≡ Carry.carry (cong Layer p)
  forward {t} = J (λ u p → assembled p ≡ Carry.carry (cong Layer p))
    (cong (Natural.FiberMap.section-map B (X₁ t) (X₀ t) (X₁ t) (X₀ t) (f t) (f t))
        (funExt λ b → Carry.carry-refl (fiber∙ (f t b)))
      ∙ sym (Carry.carry-refl (Layer t)))
