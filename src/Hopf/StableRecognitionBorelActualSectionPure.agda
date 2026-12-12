{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualSectionPure where

-- The actual adjacent section relative product on every pair of pure
-- insertions, in the ORIGINAL source FirstPage coordinates.  Its target
-- carry is an explicit pointwise EM cast, retained in the decoder.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalCohomologyNaturality as LocalNatural
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCoefficientCup as Coefficients
import Hopf.StableRecognitionBorelCupScalarNaturality as Scalars
import Hopf.StableRecognitionBorelSectionScalarPairing as ScalarPairing
import Hopf.StableRecognitionBorelPureSectionSum as Sum
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelSectionProductShift as Shift
import Hopf.StableRecognitionBorelActualSectionCup as Actual
import Hopf.StableRecognitionBorelLayerCup as Candidate
import Hopf.StableRecognitionBorelRelativePureFormula as Formula
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative

module At (B : Type) (F : B → Type) (q r : ℕ)
  (c : (b : B) → Cohomology.coHom q ℤ/2 (F b))
  (d : (b : B) → Cohomology.coHom r ℤ/2 (F b)) where
  private
    module C (b : B) = Coefficients.Coefficients (F b) q r
    module E = Local.At B C.E
    module Double = Two.At ℤ/2 Scalars.field-double
    c-two : (b : B) → Two.ExponentTwo (C.C b)
    c-two b = Double.cohomology-double (F b) q
    d-two : (b : B) → Two.ExponentTwo (C.D b)
    d-two b = Double.cohomology-double (F b) r
    e-two : (b : B) → Two.ExponentTwo (C.E b)
    e-two b = Double.cohomology-double (F b) (q +' r)
    module Scalar (b : B) = Scalars.At (C.C b) (C.D b) (C.E b)
      (c-two b) (d-two b) (e-two b) (C.tensor-hom b) (c b) (d b)
    module Left = LocalNatural.FamilyMap B B (λ _ → ℤ/2) C.C (λ b → b) Scalar.left
    module Right = LocalNatural.FamilyMap B B (λ _ → ℤ/2) C.D (λ b → b) Scalar.right
    module Target = LocalNatural.FamilyMap B B (λ _ → ℤ/2) C.E (λ b → b) Scalar.target
    module S = ScalarPairing.At B C.C C.D C.E c-two d-two e-two C.tensor-hom c d
    module T = Transport.At B C.E

  insert-left : (p : ℕ) → Cohomology.coHom p ℤ/2 B → Local.At.H B C.C p
  insert-left p = fst (Left.cohomology p)

  insert-right : (s : ℕ) → Cohomology.coHom s ℤ/2 B → Local.At.H B C.D s
  insert-right s = fst (Right.cohomology s)

  insert-target : (t : ℕ) → Cohomology.coHom t ℤ/2 B → E.H t
  insert-target t = fst (Target.cohomology t)

  module InDegree (n j p s : ℕ) where
    degree : ℕ
    degree = Mapping.height (suc (suc n)) j

    private
      k = suc (suc n)
      l = suc (suc j)
      count = suc (suc degree)
      t = p +' s
      M = k + p
      N = l + s
      H = M +' N
      layer-degree = Mapping.height (suc (suc (n + p))) (j + s)
      high = suc (suc layer-degree)
      low = count + t
      module A = Actual.At B F (n + p) (j + s) q r
      module X = Sections.Family B F (n + p) q
      module Y = Sections.Family B F (j + s) r
      module Z = Sections.Family B F (suc layer-degree) (q +' r)
      module PX = Sections.FirstPage B F n p q
      module PY = Sections.FirstPage B F j s r
      module Pure = Sum.At.InDegree B C.C C.D C.E c-two d-two e-two C.tensor-hom c d n j p s

      old-degree : H ≡ high
      old-degree = Candidate.At.target-degree B (n + p) (j + s) q r

    cast-degree : H ≡ low
    cast-degree = Pure.target-degree ∙ Mapping.height-sum count t

    target-carry : high ≡ low
    target-carry = sym old-degree ∙ cast-degree

    original : X.ActualLayer ⋀∙ Y.ActualLayer →∙ Ω Z.ActualLayer
    original = A.original

    target : Z.ActualLayer →∙ E.Cochains (suc low)
    target = T.cast (cong suc target-carry) ∘∙ ≃∙map Z.layer-to-sections

    private
      left = ≃∙map X.layer-to-sections
      right = ≃∙map Y.layer-to-sections
      module R = Relative.At X.ActualLayer Y.ActualLayer Z.ActualLayer original n j

      standard-shape : A.standard ≡ T.cast old-degree ∘∙ S.standard M N
      standard-shape = ⋀→∙Homogeneous≡
        (isHomogeneousPi (λ b → isHomogeneousEM {G = C.E b} high))
        (λ _ _ → funExt λ _ → refl)

      module Move = Shift.At B C.E H high low old-degree cast-degree
        X.ActualLayer Y.ActualLayer Z.ActualLayer
        (Local.At.Cochains B C.C M) (Local.At.Cochains B C.D N)
        left right (≃∙map Z.layer-to-sections) original A.standard (S.standard M N)
        standard-shape A.coordinates

    opaque
      square : (≃∙map (E.step low) ∘∙ Ω→ target) ∘∙ original
        ≡ (T.cast cast-degree ∘∙ S.standard M N) ∘∙ (left ⋀→∙ right)
      square = Move.square

    private
      module Result = Formula.At.InDegree.Over B C.C C.D C.E c-two d-two e-two C.tensor-hom c d
        n j p s cast-degree X.ActualLayer Y.ActualLayer Z.ActualLayer left right target original square

    product = R.product

    target-value : fst (πGr (suc (suc degree)) Z.ActualLayer) → E.H t
    target-value z = Iso.fun (fst (E.coefficientGroupIso-sum (suc (suc degree)) t))
      (fst (πHom (suc (suc degree)) target) z)

    opaque
      formula : (x : fst (πGr (suc n) X.ActualLayer)) (y : fst (πGr (suc j) Y.ActualLayer))
        (u : Cohomology.coHom p ℤ/2 B) (v : Cohomology.coHom s ℤ/2 B)
        → Iso.fun (fst PX.actual-first-page-group) x ≡ insert-left p u
        → Iso.fun (fst PY.actual-first-page-group) y ≡ insert-right s v
        → target-value (product x y)
          ≡ insert-target t (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} u v)
      formula = Result.formula
