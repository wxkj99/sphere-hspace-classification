{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelRelativeUnitFormula where

-- The original relative GrIso-pi/Omega coordinate followed by the
-- literal-sum local decoder preserves the full left-unit formula.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelSectionScalarPairing as Section
import Hopf.StableRecognitionBorelLocalUnitSum as Unit
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelLocalSumCoordinates as Sum
import Hopf.StableRecognitionBorelRelativeSectionCoordinates as Coordinates
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionSmashPairingPostNaturality as Post

module At (B : Type) (C D : B → AbGroup ℓ-zero)
  (c-two : (b : B) → Two.ExponentTwo (C b))
  (d-two : (b : B) → Two.ExponentTwo (D b))
  (β : (b : B) → AbGroupHom (C b ⨂ D b) (D b))
  (unit : (b : B) → fst (C b))
  (unit-law : (b : B) (y : fst (D b)) → fst (β b) (unit b ⊗ y) ≡ y)
  (n j p : ℕ) where
  private
    k = suc (suc n)
    l = suc (suc j)
    degree = Height.height k j
    a = suc degree
    count = suc a
    M = k + 0
    N = l + p
    H = M +' N
    low = count + p
    module LC = Local.At B C
    module LD = Local.At B D
    module S = Section.At B C D D c-two d-two d-two β unit (λ b → AbGroupStr.0g (snd (D b)))
    module U = Unit.At B C D c-two d-two β unit unit-law n j p
    module T = Transport.At B D
    module Product = Integral.At (LC.Cochains M) (LD.Cochains N) (LD.Cochains H)
      (S.standard M N) n j

  module Over (cast-degree : H ≡ low) (X Y Z : Pointed₀)
    (left : X →∙ LC.Cochains M) (right : Y →∙ LD.Cochains N)
    (target : Z →∙ LD.Cochains (suc low)) (μ : X ⋀∙ Y →∙ Ω Z)
    (square : (≃∙map (LD.step low) ∘∙ Ω→ target) ∘∙ μ
      ≡ (T.cast cast-degree ∘∙ S.standard M N) ∘∙ (left ⋀→∙ right)) where
    private
      ν = T.cast cast-degree ∘∙ S.standard M N
      module R = Relative.At X Y Z μ n j
      module C₀ = Coordinates.At.Over B C D D n j 0 p X Y Z left right target μ ν square
      module Cast = Post.At.InDegree (LC.Cochains M) (LD.Cochains N)
        (LD.Cochains H) (LD.Cochains low) (S.standard M N) (T.cast cast-degree)
        (isHomogeneousPi (λ b → isHomogeneousEM {G = D b} low)) n j

    formula : (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
      → Iso.fun (fst (LC.coefficientGroupIso-sum (suc n) 0))
          (fst (πHom (suc n) left) x) ≡ ST.∣ unit ∣₂
      → Iso.fun (fst (LD.coefficientGroupIso-sum (suc a) p))
          (fst (πHom (suc a) target) (R.product x y))
        ≡ Iso.fun (fst (LD.coefficientGroupIso-sum (suc j) p))
          (fst (πHom (suc j) right) y)
    formula x y unit-coordinate = C₀.formula x y
      ∙ cong (Iso.fun (fst (LD.coefficientGroupIso-sum a p)))
          (Cast.product (fst (πHom (suc n) left) x) (fst (πHom (suc j) right) y))
      ∙ Sum.At.sum-value B D a p
          (fst (πHom a (T.cast cast-degree))
            (Product.product (fst (πHom (suc n) left) x) (fst (πHom (suc j) right) y)))
      ∙ T.cast-value count p H low cast-degree (sym (Height.height-sum count p))
          (Product.product (fst (πHom (suc n) left) x) (fst (πHom (suc j) right) y))
      ∙ U.formula (cast-degree ∙ sym (Height.height-sum count p))
          (fst (πHom (suc n) left) x) unit-coordinate (fst (πHom (suc j) right) y)
