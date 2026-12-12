{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPureSectionSum where

-- Pure insertions lifted by the ORIGINAL literal-sum Local GroupIsos.
-- The complete product predicate is transported along both height-sum
-- paths, including the product, inputs, and all coordinate inverses.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom; AbGroup→Group)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Homotopy.Group.Base using (πGr)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalCohomologyNaturality as LocalNatural
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCupScalarNaturality as Scalar
import Hopf.StableRecognitionBorelSectionScalarPairing as Pairing
import Hopf.StableRecognitionBorelPureSectionProduct as Pure
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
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
    module P = Pure.At B C D E c-two d-two e-two β c d
    module LC = Local.At B C
    module LD = Local.At B D
    module LE = Local.At B E
    module ScalarAt (b : B) = Scalar.At (C b) (D b) (E b)
      (c-two b) (d-two b) (e-two b) (β b) (c b) (d b)
    module Left = LocalNatural.FamilyMap B B (λ _ → ℤ/2) C (λ b → b) ScalarAt.left
    module Right = LocalNatural.FamilyMap B B (λ _ → ℤ/2) D (λ b → b) ScalarAt.right
    module Target = LocalNatural.FamilyMap B B (λ _ → ℤ/2) E (λ b → b) ScalarAt.target
    module T = Transport.At B E

  module InDegree (n j p q : ℕ) where
    private
      k = suc (suc n)
      l = suc (suc j)
      degree = Mapping.height k j
      count = suc (suc degree)
      t = p +' q
      M₀ = Mapping.height k p
      N₀ = Mapping.height l q
      module F = P.InDegree n j p q
      module Native = NativeCup.At B n j p q

      LeftCoordinate : ℕ → Type
      LeftCoordinate M = GroupIso (πGr (suc n) (LC.Cochains M)) (AbGroup→Group (LC.group p))

      RightCoordinate : ℕ → Type
      RightCoordinate N = GroupIso (πGr (suc j) (LD.Cochains N)) (AbGroup→Group (LD.group q))

      product : (M N : ℕ)
        → fst (πGr (suc n) (LC.Cochains M))
        → fst (πGr (suc j) (LD.Cochains N))
        → fst (πGr (suc degree) (LE.Cochains (M +' N)))
      product M N = Integral.At.product (LC.Cochains M) (LD.Cochains N)
        (LE.Cochains (M +' N)) (S.standard M N) n j

      Statement : (M N : ℕ) → LeftCoordinate M → RightCoordinate N → Type
      Statement M N left right = (target-degree : M +' N ≡ Mapping.height count t)
        (x : Cohomology.coHom p ℤ/2 B) (y : Cohomology.coHom q ℤ/2 B)
        → T.value count t (M +' N) target-degree
            (product M N
              (Iso.inv (fst left) (fst (Left.cohomology p) x))
              (Iso.inv (fst right) (fst (Right.cohomology q) y)))
          ≡ fst (Target.cohomology t) (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} x y)

      left-native : (x : Cohomology.coHom p ℤ/2 B)
        → Iso.inv (fst (LC.coefficientGroupIso (suc n) p)) (fst (Left.cohomology p) x)
          ≡ F.left-lift x
      left-native x = cong (Iso.inv (fst (LC.coefficientGroupIso (suc n) p)))
          (sym (F.left-coordinate x))
        ∙ Iso.ret (fst (LC.coefficientGroupIso (suc n) p)) (F.left-lift x)

      right-native : (y : Cohomology.coHom q ℤ/2 B)
        → Iso.inv (fst (LD.coefficientGroupIso (suc j) q)) (fst (Right.cohomology q) y)
          ≡ F.right-lift y
      right-native y = cong (Iso.inv (fst (LD.coefficientGroupIso (suc j) q)))
          (sym (F.right-coordinate y))
        ∙ Iso.ret (fst (LD.coefficientGroupIso (suc j) q)) (F.right-lift y)

      native : Statement M₀ N₀ (LC.coefficientGroupIso (suc n) p) (LD.coefficientGroupIso (suc j) q)
      native target-degree x y = T.same-degree count t (M₀ +' N₀) target-degree Native.target-degree _
        ∙ cong (T.value count t (M₀ +' N₀) Native.target-degree)
            (cong₂ (product M₀ N₀) (left-native x) (right-native y))
        ∙ F.on-classes x y

      left-path = Mapping.height-sum k p
      right-path = Mapping.height-sum l q

      sum-formula : Statement (k + p) (l + q)
        (LC.coefficientGroupIso-sum (suc n) p) (LD.coefficientGroupIso-sum (suc j) q)
      sum-formula = transport (λ i → Statement (left-path i) (right-path i)
        (subst-filler LeftCoordinate left-path (LC.coefficientGroupIso (suc n) p) i)
        (subst-filler RightCoordinate right-path (LD.coefficientGroupIso (suc j) q) i)) native

    left-lift : Cohomology.coHom p ℤ/2 B → fst (πGr (suc n) (LC.Cochains (k + p)))
    left-lift x = Iso.inv (fst (LC.coefficientGroupIso-sum (suc n) p)) (fst (Left.cohomology p) x)

    right-lift : Cohomology.coHom q ℤ/2 B → fst (πGr (suc j) (LD.Cochains (l + q)))
    right-lift y = Iso.inv (fst (LD.coefficientGroupIso-sum (suc j) q)) (fst (Right.cohomology q) y)

    target-degree : (k + p) +' (l + q) ≡ Mapping.height count t
    target-degree = cong₂ _+'_ (sym left-path) (sym right-path) ∙ Native.target-degree

    opaque
      on-classes : (path : (k + p) +' (l + q) ≡ Mapping.height count t)
        (x : Cohomology.coHom p ℤ/2 B) (y : Cohomology.coHom q ℤ/2 B)
        → T.value count t ((k + p) +' (l + q)) path
            (product (k + p) (l + q) (left-lift x) (right-lift y))
          ≡ fst (Target.cohomology t) (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} x y)
      on-classes = sum-formula
