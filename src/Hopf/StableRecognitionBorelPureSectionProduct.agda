{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPureSectionProduct where

-- The original integral product on coefficient EM sections is computed
-- on every pair of pure coefficient insertions in the specified Local
-- finite decoder.  Ordinary base classes are lifted by the actual
-- Mapping coefficient Iso, so no representatives or choice are used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalCohomologyNaturality as LocalNatural
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCupScalarNaturality as Scalar
import Hopf.StableRecognitionBorelSectionScalarPairing as Pairing
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelMappingSmashCup as Native
import Hopf.StableRecognitionBorelMappingNativeCup as NativeCup
import Hopf.StableRecognitionSmashIntegralPairing as Integral

module At (B : Type) (C D E : B → AbGroup ℓ-zero)
  (c-two : (b : B) → Two.ExponentTwo (C b))
  (d-two : (b : B) → Two.ExponentTwo (D b))
  (e-two : (b : B) → Two.ExponentTwo (E b))
  (β : (b : B) → AbGroupHom (C b ⨂ D b) (E b))
  (c : (b : B) → fst (C b)) (d : (b : B) → fst (D b)) where
  private
    module S = Pairing.At B C D E c-two d-two e-two β c d
    module LC = Local.At B C
    module LD = Local.At B D
    module LE = Local.At B E
    module M = Mapping.At B
    module ScalarAt (b : B) = Scalar.At (C b) (D b) (E b)
      (c-two b) (d-two b) (e-two b) (β b) (c b) (d b)
    module Left = LocalNatural.FamilyMap B B (λ _ → ℤ/2) C (λ b → b) ScalarAt.left
    module Right = LocalNatural.FamilyMap B B (λ _ → ℤ/2) D (λ b → b) ScalarAt.right
    module Target = LocalNatural.FamilyMap B B (λ _ → ℤ/2) E (λ b → b) ScalarAt.target
    module Z = Transport.At B E
    module Constant = Transport.Constant B
    module Natural = Transport.Natural B (λ _ → ℤ/2) E ScalarAt.target

  module InDegree (n j p q : ℕ) where
    private
      k = suc (suc n)
      l = suc (suc j)
      high-left = Mapping.height k p
      high-right = Mapping.height l q
      H = high-left +' high-right
      degree = Mapping.height k j
      count = suc (suc degree)
      t = p +' q
      module F = NativeCup.At B n j p q
      module N = Native.At B high-left high-right
      module P = Integral.At N.X N.Y N.Z N.smash n j
      module Q = Integral.At (LC.Cochains high-left) (LD.Cochains high-right)
        (LE.Cochains H) (S.standard high-left high-right) n j
      module Square = S.InDegree high-left high-right n j

    opaque
      product : (x : fst (πGr (suc n) N.X)) (y : fst (πGr (suc j) N.Y))
        → Z.value count t H F.target-degree
            (Q.product (fst (πHom (suc n) (S.left high-left)) x)
              (fst (πHom (suc j) (S.right high-right)) y))
          ≡ fst (Target.cohomology t)
            (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q}
              (Iso.fun (M.coordinates k p) x) (Iso.fun (M.coordinates l q) y))
      product x y = cong (Z.value count t H F.target-degree) (sym (Square.product x y))
        ∙ Natural.coefficient count t H F.target-degree (P.product x y)
        ∙ cong (fst (Target.cohomology t)) (Constant.value count t H F.target-degree (P.product x y))
        ∙ cong (fst (Target.cohomology t)) (F.product x y)

    left-lift : Cohomology.coHom p ℤ/2 B → fst (πGr (suc n) (LC.Cochains high-left))
    left-lift x = fst (πHom (suc n) (S.left high-left)) (Iso.inv (M.coordinates k p) x)

    right-lift : Cohomology.coHom q ℤ/2 B → fst (πGr (suc j) (LD.Cochains high-right))
    right-lift y = fst (πHom (suc j) (S.right high-right)) (Iso.inv (M.coordinates l q) y)

    opaque
      left-coordinate : (x : Cohomology.coHom p ℤ/2 B)
        → Iso.fun (fst (LC.coefficientGroupIso (suc n) p)) (left-lift x)
          ≡ fst (Left.cohomology p) x
      left-coordinate x = Left.coefficient-natural (suc n) p (Iso.inv (M.coordinates k p) x)
        ∙ cong (fst (Left.cohomology p))
            (Constant.coefficient k p (Iso.inv (M.coordinates k p) x) ∙ Iso.sec (M.coordinates k p) x)

      right-coordinate : (y : Cohomology.coHom q ℤ/2 B)
        → Iso.fun (fst (LD.coefficientGroupIso (suc j) q)) (right-lift y)
          ≡ fst (Right.cohomology q) y
      right-coordinate y = Right.coefficient-natural (suc j) q (Iso.inv (M.coordinates l q) y)
        ∙ cong (fst (Right.cohomology q))
            (Constant.coefficient l q (Iso.inv (M.coordinates l q) y) ∙ Iso.sec (M.coordinates l q) y)

      on-classes : (x : Cohomology.coHom p ℤ/2 B) (y : Cohomology.coHom q ℤ/2 B)
        → Z.value count t H F.target-degree (Q.product (left-lift x) (right-lift y))
          ≡ fst (Target.cohomology t) (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} x y)
      on-classes x y = product (Iso.inv (M.coordinates k p) x) (Iso.inv (M.coordinates l q) y)
        ∙ cong (fst (Target.cohomology t))
            (cong₂ (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q})
              (Iso.sec (M.coordinates k p) x) (Iso.sec (M.coordinates l q) y))
