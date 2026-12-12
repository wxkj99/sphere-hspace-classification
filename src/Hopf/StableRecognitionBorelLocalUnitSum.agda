{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalUnitSum where

-- Full left unit for the native coefficient-section cup in the
-- ORIGINAL literal-sum Local GroupIsos, with arbitrary right class.
-- The degree-zero left decoder is transported as a whole GroupIso.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; AbGroupHom; AbGroup→Group)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Homotopy.Group.Base using (πGr)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalLowestCoordinates as Lowest
import Hopf.StableRecognitionBorelSectionScalarPairing as Section
import Hopf.StableRecognitionBorelLocalUnitNativeCup as Native
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelLocalSumCoordinates as Sum
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionSmashIntegralPairing as Integral

module At (B : Type) (C D : B → AbGroup ℓ-zero)
  (c-two : (b : B) → Two.ExponentTwo (C b))
  (d-two : (b : B) → Two.ExponentTwo (D b))
  (β : (b : B) → AbGroupHom (C b ⨂ D b) (D b))
  (unit : (b : B) → fst (C b))
  (unit-law : (b : B) (y : fst (D b)) → fst (β b) (unit b ⊗ y) ≡ y)
  (n m p : ℕ) where
  private
    k = suc (suc n)
    l = suc (suc m)
    U = l + p
    count = suc (suc (Height.height k m))
    module LC = Local.At B C
    module LD = Local.At B D
    module Low = Lowest.At B C
    module S = Section.At B C D D c-two d-two d-two β unit (λ b → AbGroupStr.0g (snd (D b)))
    module T = Transport.At B D
    module R = Sum.At B D
    module V = Native.At B C D c-two d-two β unit unit-law n (m + p) m p
      (sym (Height.height-sum l p))

    LeftCoordinate : ℕ → Type
    LeftCoordinate M = GroupIso (πGr (suc n) (LC.Cochains M)) (AbGroup→Group (LC.group 0))

    product-at : (M : ℕ) → fst (πGr (suc n) (LC.Cochains M))
      → fst (πGr (suc m) (LD.Cochains U))
      → fst (πGr (suc (Height.height k m)) (LD.Cochains (M +' U)))
    product-at M = Integral.At.product (LC.Cochains M) (LD.Cochains U)
      (LD.Cochains (M +' U)) (S.standard M U) n m

    Statement : (M : ℕ) → LeftCoordinate M → Type
    Statement M left = (degree : M +' U ≡ Height.height count p)
      (x : fst (πGr (suc n) (LC.Cochains M)))
      → Iso.fun (fst left) x ≡ ST.∣ unit ∣₂
      → (y : fst (πGr (suc m) (LD.Cochains U)))
      → T.value count p (M +' U) degree (product-at M x y)
        ≡ Iso.fun (fst (LD.coefficientGroupIso-sum (suc m) p)) y

    native : Statement k (Low.native (suc n))
    native degree x unit-coordinate y = V.formula degree x unit-coordinate y
      ∙ sym (R.sum-value (suc m) p y)

    left-path : PathP (λ i → LeftCoordinate (+-zero k i))
      (LC.coefficientGroupIso-sum (suc n) 0) (Low.native (suc n))
    left-path = toPathP (sym (substComposite LeftCoordinate
      (Height.height-sum k 0) (+-zero k) (LC.coefficientGroupIso (suc n) 0)))

    sum-formula : Statement (k + 0) (LC.coefficientGroupIso-sum (suc n) 0)
    sum-formula = transport (λ i → Statement (+-zero k (~ i)) (left-path (~ i))) native

  product = product-at (k + 0)

  formula : (degree : (k + 0) +' U ≡ Height.height count p)
    (x : fst (πGr (suc n) (LC.Cochains (k + 0))))
    → Iso.fun (fst (LC.coefficientGroupIso-sum (suc n) 0)) x ≡ ST.∣ unit ∣₂
    → (y : fst (πGr (suc m) (LD.Cochains U)))
    → T.value count p ((k + 0) +' U) degree (product x y)
      ≡ Iso.fun (fst (LD.coefficientGroupIso-sum (suc m) p)) y
  formula = sum-formula
