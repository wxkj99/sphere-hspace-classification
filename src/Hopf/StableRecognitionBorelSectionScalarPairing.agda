{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSectionScalarPairing where

-- A uniform family of actual F2 scalar maps gives a COMPLETE pointed
-- square from the ordinary Mapping smash cup to the coefficient-section
-- smash cup.  Its original integral product naturality is retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using
  (_⋀∙_; _⋀→∙_; _⋀∙→refl_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalCohomologyNaturality as LocalNatural
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCoefficientCup as Coefficient
import Hopf.StableRecognitionBorelCupScalarNaturality as Scalar
import Hopf.StableRecognitionBorelMappingSmashCup as Native
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashPairingInputNaturality as Input
import Hopf.StableRecognitionSmashPairingPostNaturality as Post

module At (B : Type) (C D E : B → AbGroup ℓ-zero)
  (c-two : (b : B) → Two.ExponentTwo (C b))
  (d-two : (b : B) → Two.ExponentTwo (D b))
  (e-two : (b : B) → Two.ExponentTwo (E b))
  (β : (b : B) → AbGroupHom (C b ⨂ D b) (E b))
  (c : (b : B) → fst (C b)) (d : (b : B) → fst (D b)) where
  private
    module Coeff (b : B) = Coefficient.At (C b) (D b) (E b) (β b)
    module ScalarAt (b : B) = Scalar.At (C b) (D b) (E b)
      (c-two b) (d-two b) (e-two b) (β b) (c b) (d b)
    module NaturalAt (b : B) = Coefficient.Natural ℤ/2 ℤ/2 ℤ/2
      (C b) (D b) (E b) Scalar.field-tensor (β b)
      (ScalarAt.left b) (ScalarAt.right b) (ScalarAt.target b) (ScalarAt.tensor-square b)
    module LC = Local.At B C
    module LD = Local.At B D
    module LE = Local.At B E
    module Left = LocalNatural.FamilyMap B B (λ _ → ℤ/2) C (λ b → b) ScalarAt.left
    module Right = LocalNatural.FamilyMap B B (λ _ → ℤ/2) D (λ b → b) ScalarAt.right
    module Target = LocalNatural.FamilyMap B B (λ _ → ℤ/2) E (λ b → b) ScalarAt.target

    evaluate : (M N : ℕ) (b : B)
      → LC.Cochains M ⋀∙ LD.Cochains N
        →∙ EM∙ (C b) M ⋀∙ EM∙ (D b) N
    evaluate = λ M N b → (λ f → f b) ⋀∙→refl (λ g → g b)

  standard : (M N : ℕ) → LC.Cochains M ⋀∙ LD.Cochains N →∙ LE.Cochains (M +' N)
  fst (standard M N) z b = fst (Coeff.smash b M N)
    (fst (evaluate M N b) z)
  snd (standard M N) i b = snd (Coeff.smash b M N) i

  left : (M : ℕ) → Mapping.Mapping B M →∙ LC.Cochains M
  left = Left.cochains

  right : (N : ℕ) → Mapping.Mapping B N →∙ LD.Cochains N
  right = Right.cochains

  target : (H : ℕ) → Mapping.Mapping B H →∙ LE.Cochains H
  target = Target.cochains

  opaque
    square : (M N : ℕ)
      → target (M +' N) ∘∙ Native.At.smash B M N
        ≡ standard M N ∘∙ (left M ⋀→∙ right N)
    square M N = ⋀→∙Homogeneous≡
      (isHomogeneousPi (λ b → isHomogeneousEM {G = E b} (M +' N)))
      (λ x y → funExt λ b →
        cong (fst (Coefficient.em-map (ScalarAt.target b) (M +' N)))
          (Native.At.value B M N x y b)
        ∙ NaturalAt.value b M N (x b) (y b))

  module InDegree (M N n j : ℕ) where
    private
      module Source = Native.At B M N
      homogeneous = isHomogeneousPi (λ b → isHomogeneousEM {G = E b} (M +' N))
      intermediate = standard M N ∘∙ (id∙ (LC.Cochains M) ⋀→∙ right N)
      module P = Integral.At Source.X Source.Y Source.Z Source.smash n j
      module Q = Integral.At (LC.Cochains M) (LD.Cochains N) (LE.Cochains (M +' N))
        (standard M N) n j
      module L = Input.First.InDegree Source.X (LC.Cochains M) Source.Y
        (LE.Cochains (M +' N)) (left M) intermediate homogeneous n j
      module R = Input.Second.InDegree (LC.Cochains M) Source.Y (LD.Cochains N)
        (LE.Cochains (M +' N)) (right N) (standard M N) homogeneous n j
      module T = Post.At.InDegree Source.X Source.Y Source.Z (LE.Cochains (M +' N))
        Source.smash (target (M +' N)) homogeneous n j

      factorization : standard M N ∘∙ (left M ⋀→∙ right N)
        ≡ intermediate ∘∙ (left M ⋀→∙ id∙ Source.Y)
      factorization = ⋀→∙Homogeneous≡ homogeneous (λ _ _ → refl)

    opaque
      product : (x : fst (πGr (suc n) Source.X)) (y : fst (πGr (suc j) Source.Y))
        → fst (πHom (suc P.degree) (target (M +' N))) (P.product x y)
          ≡ Q.product (fst (πHom (suc n) (left M)) x)
            (fst (πHom (suc j) (right N)) y)
      product x y = sym (T.product x y)
        ∙ cong (λ μ → Integral.At.product Source.X Source.Y (LE.Cochains (M +' N)) μ n j x y)
            (square M N ∙ factorization)
        ∙ L.product x y
        ∙ R.product (fst (πHom (suc n) (left M)) x) y
