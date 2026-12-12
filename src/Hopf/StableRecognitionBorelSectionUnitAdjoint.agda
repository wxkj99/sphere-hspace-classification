{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSectionUnitAdjoint where

-- Assemble the actual full EM unit-adjoint identity into full sections.
-- It then acts identically on EVERY right section homotopy class, at
-- every index.  This step precedes any local-coefficient quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelEMCup as Cup
import Hopf.StableRecognitionBorelEMCupCoordinates as Coefficients
import Hopf.StableRecognitionBorelEMUnitAdjoint as Unit
import Hopf.StableRecognitionBorelEMPartialLoopCoordinates as Partial
import Hopf.StableRecognitionBorelLocalPartialDecoder as LocalPartial
import Hopf.StableRecognitionSmashAdjointSquare as Square
import Hopf.StableRecognitionPointedMappingLoops as Adjoint
import Hopf.StableRecognitionSmashLoopRepresentatives as Representatives
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionWhiteheadNormalization as Composition
import Hopf.StableRecognitionLongRelativeLES as Identity

module At (B : Type) (C D : B → AbGroup ℓ-zero)
  (c-two : (b : B) → Two.ExponentTwo (C b))
  (d-two : (b : B) → Two.ExponentTwo (D b))
  (β : (b : B) → AbGroupHom (C b ⨂ D b) (D b))
  (unit : (b : B) → fst (C b))
  (unit-law : (b : B) (y : fst (D b)) → fst (β b) (unit b ⊗ y) ≡ y)
  (n j : ℕ) where
  private
    k = suc (suc n)
    module L = Local.At B C
    module R = Local.At B D
    module P (b : B) = Cup.At (C b) (D b) (D b) (β b) n j
    module K (b : B) = Coefficients.At (C b) (D b) (D b)
      (c-two b) (d-two b) (d-two b) (β b) n j
    module Decoder = LocalPartial.At B D

  X Y Z : Pointed₀
  X = L.Cochains k
  Y = R.Cochains (suc (suc j))
  Z = R.Cochains (suc (suc (Height.height k j)))

  left : (b : B) → X →∙ P.X b
  left b = (λ f → f b) , refl

  right : (b : B) → Y →∙ P.Y b
  right b = (λ f → f b) , refl

  target : (b : B) → Z →∙ P.Z b
  target b = (λ f → f b) , refl

  pairing : X ⋀∙ Y →∙ Z
  fst pairing z b = fst (P.map b ∘∙ (left b ⋀→∙ right b)) z
  snd pairing i b = snd (P.map b ∘∙ (left b ⋀→∙ right b)) i

  private
    square : (b : B) → target b ∘∙ pairing ≡ P.map b ∘∙ (left b ⋀→∙ right b)
    square b = →∙Homogeneous≡ (isHomogeneousEM {G = D b} (suc (suc (Height.height k j)))) refl
    module A = Adjoint.Smash X Y Z pairing
    module S (b : B) = Square.At X Y Z (P.X b) (P.Y b) (P.Z b)
      (left b) (right b) (target b) pairing (P.map b)
      (isHomogeneousEM {G = D b} (suc (suc (Height.height k j)))) (square b)

  UnitCoordinate : typ ((Ω^ k) X) → Type
  UnitCoordinate p = (b : B)
    → Iso.fun (fst (K.left-coordinate b)) ST.∣ fst (Ω^→ k (left b)) p ∣₂ ≡ unit b

  module WithLoop (p : typ ((Ω^ k) X)) (unit-coordinate : UnitCoordinate p) where
    private
      module U (b : B) = Unit.At.WithLoop (C b) (D b) (c-two b) (d-two b)
        (β b) (unit b) (unit-law b) n j (fst (Ω^→ k (left b)) p) (unit-coordinate b)

    action : Y →∙ Y
    action = ≃∙map (Decoder.decode k j) ∘∙ fst (A.adjoint k) p

    value : (y : typ Y) → fst action y ≡ y
    value y = funExt λ b → Decoder.value k j (fst (fst (A.adjoint k) p) y) b
      ∙ cong (fst (fst (Partial.At.decode (D b) k j)))
          (cong (λ f → fst f y) (S.value b k p))
      ∙ cong (λ f → fst f (y b)) (U.pointed b)

    pointed : action ≡ id∙ Y
    pointed = →∙Homogeneous≡
      (isHomogeneousPi (λ b → isHomogeneousEM {G = D b} (suc (suc j)))) (funExt value)

    module InIndex (m : ℕ) where
      private
        module Product = Integral.At X Y Z pairing n m
        module Reps = Representatives.At X Y Z pairing n m
        coordinate = Integral.loop-coordinate Z k m

      product : (y : fst (πGr (suc m) Y))
        → fst (πHom (suc m) (≃∙map (Decoder.decode k j)))
            (Iso.inv (fst coordinate) (Product.product ST.∣ p ∣₂ y)) ≡ y
      product y = cong (fst (πHom (suc m) (≃∙map (Decoder.decode k j))))
          (cong (Iso.inv (fst coordinate)) (Reps.on-first p y)
            ∙ Iso.ret (fst coordinate) (fst (πHom (suc m) (fst (A.adjoint k) p)) y))
        ∙ sym (Composition.π-compose (suc m) (≃∙map (Decoder.decode k j)) (fst (A.adjoint k) p) y)
        ∙ cong (λ f → fst (πHom (suc m) f) y) pointed
        ∙ Identity.π-identity (suc m) Y y
