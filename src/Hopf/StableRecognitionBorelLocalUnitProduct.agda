{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalUnitProduct where

-- The genuine section product, decoded by the original TOTAL local
-- coefficient coordinate, has a left unit on arbitrary right classes.
-- The only unit condition is the actual degree-zero coefficient value
-- of the left class; no choice of representatives or finite basis.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.Loopspace using (Ω^_)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalLowestCoordinates as Lowest
import Hopf.StableRecognitionEMLoopNormalization as Normalization
import Hopf.StableRecognitionBorelSectionUnitAdjoint as Unit
import Hopf.StableRecognitionBorelLocalPartialTotal as Total
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionSmashIntegralPairing as Integral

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
    H = suc (suc (Height.height k j))
    U = suc (suc j)
    count = suc (suc (Height.height k m))
    module Left = Local.At B C
    module Right = Local.At B D
    module Low = Lowest.At B C
    module S = Unit.At B C D c-two d-two β unit unit-law n j
    module T = Total.At B D k j m p right-degree
    module Dst = Transport.At B D
    module P = Integral.At S.X S.Y S.Z S.pairing n m

  left-coordinate = Low.native (suc n)
  target-degree = T.target-degree
  product = P.product

  private
    unit-loop : (z : typ ((Ω^ k) S.X))
      → Iso.fun (fst left-coordinate) ST.∣ z ∣₂ ≡ ST.∣ unit ∣₂
      → S.UnitCoordinate z
    unit-loop z value b =
      Normalization.At.sphere-to-loop (C b) (c-two b) n
        (fst (πHom (suc n) (S.left b)) ST.∣ z ∣₂)
      ∙ sym (Low.value (suc n) b ST.∣ z ∣₂)
      ∙ cong (Low.at-zero b) value

    on-loop : (z : typ ((Ω^ k) S.X))
      → Iso.fun (fst left-coordinate) ST.∣ z ∣₂ ≡ ST.∣ unit ∣₂
      → (y : fst (πGr (suc m) S.Y))
      → Dst.value count p H target-degree (product ST.∣ z ∣₂ y)
        ≡ Dst.value l p U right-degree y
    on-loop z unit-coordinate y = sym (T.decoder (product ST.∣ z ∣₂ y))
      ∙ cong (Dst.value l p U right-degree)
          (S.WithLoop.InIndex.product z (unit-loop z unit-coordinate) m y)

  formula : (x : fst (πGr (suc n) S.X))
    → Iso.fun (fst left-coordinate) x ≡ ST.∣ unit ∣₂
    → (y : fst (πGr (suc m) S.Y))
    → Dst.value count p H target-degree (product x y)
      ≡ Dst.value l p U right-degree y
  formula = ST.elim (λ _ → isProp→isSet
    (isPropΠ λ _ → isPropΠ λ _ → ST.squash₂ _ _)) on-loop

  on-classes : (y : fst (πGr (suc m) S.Y))
    → Dst.value count p H target-degree
        (product (Iso.inv (fst left-coordinate) ST.∣ unit ∣₂) y)
      ≡ Dst.value l p U right-degree y
  on-classes = formula (Iso.inv (fst left-coordinate) ST.∣ unit ∣₂)
    (Iso.sec (fst left-coordinate) ST.∣ unit ∣₂)
