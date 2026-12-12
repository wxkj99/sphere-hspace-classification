{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSmashProductFaithfulness where

-- Equality of the ORIGINAL lowest integral bilinear products detects
-- equality of the whole pointed EM smash maps. The proof subtracts
-- the two actual maps and uses the two-variable nullity detector; it
-- does not assume that universal smash classes generate a homotopy
-- group, nor infer a section map from pointwise pi equalities.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; π'Gr≅πGr; 1π)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
  using (_+ₖ_; -ₖ_; -0ₖ; rUnitₖ; lUnitₖ; lCancelₖ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Tactics.NatSolver
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.HITs.SetTruncation as ST
import Sphere.EMDetect as Detect
import Sphere.EMEval as Evaluation
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionEMMapFaithfulness as Unary
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionSmashPairingEvaluation as ProductEvaluation
import Hopf.StableRecognitionBorelSmashProductNull as Null

module At (C D E : AbGroup ℓ-zero) (n j : ℕ) where
  private
    k = suc (suc n)
    l = suc (suc j)

  degree : ℕ
  degree = Height.height k j

  X Y Z Domain : Pointed₀
  X = EM∙ C k
  Y = EM∙ D l
  Z = EM∙ E (suc (suc degree))
  Domain = X ⋀∙ Y

  private
    module U = Pairing.At X Y Domain (id∙ Domain) n j
    module P (μ : Domain →∙ Z) = Pairing.At X Y Z μ n j
    module V (μ : Domain →∙ Z) = ProductEvaluation.At.On X Y n j Z μ
      (isHomogeneousEM (suc (suc degree)))

    coordinate : GroupEquiv (πGr (suc degree) Z) (AbGroup→Group E)
    coordinate = compGroupEquiv
      (GroupIso→GroupEquiv (Detect.EM-π-canonical E (suc degree)))
      (Evaluation.eval-orientation E degree)

    critical-height : 4 + degree ≡ 6 + (n + j)
    critical-height = cong (4 +_) (Height.height-sum k j) ∙ solveℕ!

    truncated : isOfHLevel (6 + (n + j)) (typ Z)
    truncated = subst (λ r → isOfHLevel r (typ Z)) critical-height
      (hLevelEM E (suc (suc degree)))

    sphere : (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
      → fst (Cubical.Homotopy.Group.Base.π'Gr (suc degree) Domain)
    sphere x y = Iso.inv (fst (π'Gr≅πGr (suc degree) Domain)) (U.product x y)

    evaluate-product : (μ : Domain →∙ Z)
      (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
      → Evaluation.ev degree Domain E ST.∣ fst μ ∣₂ (sphere x y)
        ≡ fst (fst coordinate) (P.product μ x y)
    evaluate-product μ x y = Evaluation.eval-π-compatible degree Domain E μ (sphere x y)
      ∙ cong (fst (fst coordinate))
        (cong (fst (πHom (suc degree) μ))
          (Iso.sec (fst (π'Gr≅πGr (suc degree) Domain)) (U.product x y))
         ∙ sym (V.evaluation μ x y))

  SameProduct : (μ ν : Domain →∙ Z) → Type
  SameProduct μ ν = (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
    → P.product μ x y ≡ P.product ν x y

  module Compare (μ ν : Domain →∙ Z) (same : SameProduct μ ν) where
    private
      d = suc (suc degree)

      add : typ Z → typ Z → typ Z
      add = _+ₖ_ {G = E} {n = d}

      neg : typ Z → typ Z
      neg = -ₖ_ {G = E} {n = d}

      difference : Domain →∙ Z
      fst difference z = add (fst μ z) (neg (fst ν z))
      snd difference = cong₂ add (snd μ) (cong neg (snd ν) ∙ -0ₖ d)
        ∙ rUnitₖ d (0ₖ d)

      same-evaluation : (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
        → Evaluation.ev degree Domain E ST.∣ fst μ ∣₂ (sphere x y)
          ≡ Evaluation.ev degree Domain E ST.∣ fst ν ∣₂ (sphere x y)
      same-evaluation x y = evaluate-product μ x y
        ∙ cong (fst (fst coordinate)) (same x y)
        ∙ sym (evaluate-product ν x y)

      evaluation-zero : (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
        → Evaluation.ev degree Domain E ST.∣ fst difference ∣₂ (sphere x y)
          ≡ AbGroupStr.0g (snd E)
      evaluation-zero x y =
        IsGroupHom.pres· (snd (Unary.evaluation-in-class degree Domain E (sphere x y)))
          ST.∣ fst μ ∣₂ (Cohomology.-ₕ_ {n = d} {G = E} ST.∣ fst ν ∣₂)
        ∙ cong (AbGroupStr._+_ (snd E)
            (Evaluation.ev degree Domain E ST.∣ fst μ ∣₂ (sphere x y)))
          (IsGroupHom.presinv (snd (Unary.evaluation-in-class degree Domain E (sphere x y)))
            ST.∣ fst ν ∣₂)
        ∙ cong (λ z → AbGroupStr._+_ (snd E) z
            (AbGroupStr.-_ (snd E) (Evaluation.ev degree Domain E ST.∣ fst ν ∣₂ (sphere x y))))
          (same-evaluation x y)
        ∙ AbGroupStr.+InvR (snd E)
            (Evaluation.ev degree Domain E ST.∣ fst ν ∣₂ (sphere x y))

      difference-products-zero : Null.At.ProductsZero C D n j Z truncated difference
      difference-products-zero x y = isoFunInjective (equivToIso (fst coordinate)) _ _
        (sym (evaluate-product difference x y) ∙ evaluation-zero x y
         ∙ sym (IsGroupHom.pres1 (snd coordinate)))

      difference-null : difference ≡ const∙ Domain Z
      difference-null = Null.At.From.null C D n j Z truncated difference difference-products-zero

      equal-at : (z : typ Domain) → fst μ z ≡ fst ν z
      equal-at z = sym (rUnitₖ d (fst μ z))
        ∙ cong (add (fst μ z)) (sym (lCancelₖ d (fst ν z)))
        ∙ assocₖ d (fst μ z) (neg (fst ν z)) (fst ν z)
        ∙ cong (λ w → add w (fst ν z)) (cong (λ f → fst f z) difference-null)
        ∙ lUnitₖ d (fst ν z)

    opaque
      faithful : μ ≡ ν
      faithful = →∙Homogeneous≡ (isHomogeneousEM d) (funExt equal-at)
