{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelRelativePureFormula where

-- Combine the original relative product coordinate with the checked
-- pure-section formula.  The input square is a whole pointed equality,
-- and its target carries the stated literal EM-degree cast.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalCohomologyNaturality as LocalNatural
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCupScalarNaturality as Scalar
import Hopf.StableRecognitionBorelSectionScalarPairing as Pairing
import Hopf.StableRecognitionBorelPureSectionSum as Pure
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelLocalSumCoordinates as Sum
import Hopf.StableRecognitionBorelRelativeSectionCoordinates as Coordinates
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionSmashPairingPostNaturality as Post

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
      a = suc degree
      count = suc a
      t = p +' q
      M = k + p
      N = l + q
      H = M +' N
      low = count + t
      module P = Pure.At.InDegree B C D E c-two d-two e-two β c d n j p q
      module Product = Integral.At (LC.Cochains M) (LD.Cochains N)
        (LE.Cochains H) (S.standard M N) n j

    module Over (cast-degree : H ≡ low) (X Y Z : Pointed₀)
      (left : X →∙ LC.Cochains M)
      (right : Y →∙ LD.Cochains N)
      (target : Z →∙ LE.Cochains (suc low))
      (μ : X ⋀∙ Y →∙ Ω Z)
      (square : (≃∙map (LE.step low) ∘∙ Ω→ target) ∘∙ μ
        ≡ (T.cast cast-degree ∘∙ S.standard M N) ∘∙ (left ⋀→∙ right)) where
      private
        ν = T.cast cast-degree ∘∙ S.standard M N
        module R = Relative.At X Y Z μ n j
        module Q = Integral.At (LC.Cochains M) (LD.Cochains N) (LE.Cochains low) ν n j
        module C₀ = Coordinates.At.Over B C D E n j p q X Y Z left right target μ ν square
        module Cast = Post.At.InDegree (LC.Cochains M) (LD.Cochains N)
          (LE.Cochains H) (LE.Cochains low) (S.standard M N) (T.cast cast-degree)
          (isHomogeneousPi (λ b → isHomogeneousEM {G = E b} low)) n j

        left-pure : (x : fst (πGr (suc n) X)) (u : Cohomology.coHom p ℤ/2 B)
          → Iso.fun (fst (LC.coefficientGroupIso-sum (suc n) p))
              (fst (πHom (suc n) left) x) ≡ fst (Left.cohomology p) u
          → fst (πHom (suc n) left) x ≡ P.left-lift u
        left-pure x u given = sym (Iso.ret (fst (LC.coefficientGroupIso-sum (suc n) p)) _)
          ∙ cong (Iso.inv (fst (LC.coefficientGroupIso-sum (suc n) p))) given

        right-pure : (y : fst (πGr (suc j) Y)) (v : Cohomology.coHom q ℤ/2 B)
          → Iso.fun (fst (LD.coefficientGroupIso-sum (suc j) q))
              (fst (πHom (suc j) right) y) ≡ fst (Right.cohomology q) v
          → fst (πHom (suc j) right) y ≡ P.right-lift v
        right-pure y v given = sym (Iso.ret (fst (LD.coefficientGroupIso-sum (suc j) q)) _)
          ∙ cong (Iso.inv (fst (LD.coefficientGroupIso-sum (suc j) q))) given

      opaque
        formula : (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
          (u : Cohomology.coHom p ℤ/2 B) (v : Cohomology.coHom q ℤ/2 B)
          → Iso.fun (fst (LC.coefficientGroupIso-sum (suc n) p))
              (fst (πHom (suc n) left) x) ≡ fst (Left.cohomology p) u
          → Iso.fun (fst (LD.coefficientGroupIso-sum (suc j) q))
              (fst (πHom (suc j) right) y) ≡ fst (Right.cohomology q) v
          → Iso.fun (fst (LE.coefficientGroupIso-sum (suc a) t))
              (fst (πHom (suc a) target) (R.product x y))
            ≡ fst (Target.cohomology t)
              (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} u v)
        formula x y u v x-pure y-pure = C₀.formula x y
          ∙ cong (Iso.fun (fst (LE.coefficientGroupIso-sum a t)))
              (cong₂ Q.product (left-pure x u x-pure) (right-pure y v y-pure)
               ∙ Cast.product (P.left-lift u) (P.right-lift v))
          ∙ Sum.At.sum-value B E a t
              (fst (πHom a (T.cast cast-degree)) (Product.product (P.left-lift u) (P.right-lift v)))
          ∙ T.cast-value count t H low cast-degree (sym (Mapping.height-sum count t))
              (Product.product (P.left-lift u) (P.right-lift v))
          ∙ P.on-classes (cast-degree ∙ sym (Mapping.height-sum count t)) u v
