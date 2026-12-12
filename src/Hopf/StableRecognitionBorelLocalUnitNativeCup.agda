{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalUnitNativeCup where

-- Remove only the explicitly displayed high-degree EM cast from the
-- full unit theorem, returning to the SAME native section smash cup
-- used in the original actual section-product coordinate square.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_)
open import Cubical.HITs.SmashProduct.Base using (⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalLowestCoordinates as Lowest
import Hopf.StableRecognitionBorelSectionScalarPairing as Section
import Hopf.StableRecognitionBorelSectionUnitAdjoint as Adjoint
import Hopf.StableRecognitionBorelLocalUnitProduct as Unit
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelEMCup as Cup
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashPairingPostNaturality as Post

module At (B : Type) (C D : B → AbGroup ℓ-zero)
  (c-two : (b : B) → Two.ExponentTwo (C b))
  (d-two : (b : B) → Two.ExponentTwo (D b))
  (β : (b : B) → AbGroupHom (C b ⨂ D b) (D b))
  (unit : (b : B) → fst (C b))
  (unit-law : (b : B) (y : fst (D b)) → fst (β b) (unit b ⊗ y) ≡ y)
  (n j m p : ℕ) (right-degree : suc (suc j) ≡ Height.height (suc (suc m)) p) where
  private
    k = suc (suc n)
    l = suc (suc m)
    U = suc (suc j)
    H = k +' U
    NormH = suc (suc (Height.height k j))
    count = suc (suc (Height.height k m))
    first = Cup.Degrees.target-degree n j
    module LC = Local.At B C
    module LD = Local.At B D
    module S = Section.At B C D D c-two d-two d-two β unit (λ b → AbGroupStr.0g (snd (D b)))
    module A = Adjoint.At B C D c-two d-two β unit unit-law n j
    module V = Unit.At B C D c-two d-two β unit unit-law n j m p right-degree
    module T = Transport.At B D
    module P = Integral.At A.X A.Y (LD.Cochains H) (S.standard k U) n m
    module N = Post.At.InDegree A.X A.Y (LD.Cochains H) (LD.Cochains NormH)
      (S.standard k U) (T.cast first)
      (isHomogeneousPi (λ b → isHomogeneousEM {G = D b} NormH)) n m

    shape : A.pairing ≡ T.cast first ∘∙ S.standard k U
    shape = ⋀→∙Homogeneous≡
      (isHomogeneousPi (λ b → isHomogeneousEM {G = D b} NormH)) (λ _ _ → refl)

  product = P.product
  left-coordinate = V.left-coordinate
  target-degree = first ∙ V.target-degree

  formula : (degree : H ≡ Height.height count p)
    (x : fst (πGr (suc n) A.X))
    → Iso.fun (fst left-coordinate) x ≡ ST.∣ unit ∣₂
    → (y : fst (πGr (suc m) A.Y))
    → T.value count p H degree (product x y)
      ≡ T.value l p U right-degree y
  formula degree x unit-coordinate y = T.same-degree count p H degree target-degree (product x y)
    ∙ sym (T.cast-value count p H NormH first V.target-degree (product x y))
    ∙ cong (T.value count p NormH V.target-degree) (sym (N.product x y))
    ∙ cong (T.value count p NormH V.target-degree)
        (cong (λ pairing → Integral.At.product A.X A.Y (LD.Cochains NormH) pairing n m x y) (sym shape))
    ∙ V.formula x unit-coordinate y
