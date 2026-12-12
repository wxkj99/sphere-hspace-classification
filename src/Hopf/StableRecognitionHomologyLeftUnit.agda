{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionHomologyLeftUnit where

-- A left unit is retained by the SAME actual homology pairing.
-- The cycle and the next-page unit are supplied by their actual
-- constructions; no representative choice or ring structure is used.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionHomologyPairing
open import Hopf.StableRecognitionSignedWindowPairing

module At {ℓ : Level} {R : Ring ℓ} {W V : Window {R = R}}
  (pairing : CyclePairing W V V) (unit : Homology.Cycles.H₁ W)
  (unit-value : (y : Homology.Cycles.H₁ V)
    → fst (Bilinear.value (CyclePairing.cycles pairing) unit y) ≡ fst y) where
  private
    module HW = Homology W
    module HV = Homology V
    module Product = Induced pairing

  cycles-left : (y : HV.Cycles.H₁)
    → Bilinear.value (CyclePairing.cycles pairing) unit y ≡ y
  cycles-left y = HV.Cycles.cycle-path (unit-value y)

  homology-left : (y : HV.H)
    → Bilinear.value Product.bilinear (HW.cycle-class unit) y ≡ y
  homology-left = SQ.elimProp (λ _ → SQ.squash/ _ _)
    (λ y → Product.product-on-cycles unit y ∙ cong HV.cycle-class (cycles-left y))

  module WithNext {A B : LeftModule R ℓ}
    (left : LinearIso HW.H-module A) (right : LinearIso HV.H-module B)
    (next : Bilinear A B B) (next-unit : fst A)
    (unit-next : next-unit ≡ fst (LinearIso.forward left) (HW.cycle-class unit))
    (square : (x : HW.H) (y : HV.H)
      → Bilinear.value next (fst (LinearIso.forward left) x) (fst (LinearIso.forward right) y)
        ≡ fst (LinearIso.forward right) (Bilinear.value Product.bilinear x y)) where

    next-left : (y : fst B) → Bilinear.value next next-unit y ≡ y
    next-left y = cong₂ (Bilinear.value next) unit-next (sym (LinearIso.section right y))
      ∙ square (HW.cycle-class unit) (fst (LinearIso.backward right) y)
      ∙ cong (fst (LinearIso.forward right)) (homology-left (fst (LinearIso.backward right) y))
      ∙ LinearIso.section right y

module Signed {ℓ : Level} {R : Ring ℓ} {W V : Window {R = R}}
  (pairing : SignedPairing W V V) (unit : Homology.Cycles.H₁ W)
  (unit-left : (y : fst (Window.center V))
    → Bilinear.value (SignedPairing.center-center pairing) (fst unit) y ≡ y) where

  private
    module Result = At (FromSigned.pairing pairing) unit (λ y → unit-left (fst y))

  open Result public using (cycles-left; homology-left; module WithNext)
