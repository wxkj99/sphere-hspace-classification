{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelRelativeSectionCoordinates where

-- Decode a genuine relative product from a WHOLE pointed section
-- square.  Both the original relative GrIso and the original literal-
-- sum Local GroupIso occur in the result; neither is silently replaced.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalCoefficientStepSum as Step
import Hopf.StableRecognitionFiberNaturality as Fiber
import Hopf.StableRecognitionPiLoopNaturality as Loop
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionSmashPairingInputNaturality as Input
import Hopf.StableRecognitionSmashPairingPostNaturality as Post

module At (B : Type) (C D E : B → AbGroup ℓ-zero) (n j p q : ℕ) where
  private
    k = suc (suc n)
    l = suc (suc j)
    degree = Mapping.height k j
    a = suc degree
    count = suc a
    t = p +' q
    module LC = Local.At B C
    module LD = Local.At B D
    module LE = Local.At B E

  module Over (X Y Z : Pointed₀)
    (left : X →∙ LC.Cochains (k + p))
    (right : Y →∙ LD.Cochains (l + q))
    (target : Z →∙ LE.Cochains (suc (count + t)))
    (μ : X ⋀∙ Y →∙ Ω Z)
    (ν : LC.Cochains (k + p) ⋀∙ LD.Cochains (l + q) →∙ LE.Cochains (count + t))
    (square : (≃∙map (LE.step (count + t)) ∘∙ Ω→ target) ∘∙ μ
      ≡ ν ∘∙ (left ⋀→∙ right)) where
    private
      low = LE.Cochains (count + t)
      homogeneous = isHomogeneousPi (λ b → isHomogeneousEM {G = E b} (count + t))
      f = ≃∙map (LE.step (count + t)) ∘∙ Ω→ target
      intermediate = ν ∘∙ (id∙ (LC.Cochains (k + p)) ⋀→∙ right)
      module R = Relative.At X Y Z μ n j
      module Q = Integral.At (LC.Cochains (k + p)) (LD.Cochains (l + q)) low ν n j
      module LInput = Input.First.InDegree X (LC.Cochains (k + p)) Y low
        left intermediate homogeneous n j
      module RInput = Input.Second.InDegree (LC.Cochains (k + p)) Y (LD.Cochains (l + q)) low
        right ν homogeneous n j
      module Target = Post.At.InDegree X Y (Ω Z) low μ f homogeneous n j

      factorization : ν ∘∙ (left ⋀→∙ right) ≡ intermediate ∘∙ (left ⋀→∙ id∙ Y)
      factorization = ⋀→∙Homogeneous≡ homogeneous (λ _ _ → refl)

    opaque
      formula : (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
        → Iso.fun (fst (LE.coefficientGroupIso-sum (suc a) t))
            (fst (πHom (suc a) target) (R.product x y))
          ≡ Iso.fun (fst (LE.coefficientGroupIso-sum a t))
            (Q.product (fst (πHom (suc n) left) x) (fst (πHom (suc j) right) y))
      formula x y = cong (Iso.fun (fst (LE.coefficientGroupIso-sum (suc a) t)))
          (sym (Loop.one a target (R.P.product x y)))
        ∙ Step.At.step-coordinate-sum B E a t
            (fst (πHom a (Ω→ target)) (R.P.product x y))
        ∙ cong (Iso.fun (fst (LE.coefficientGroupIso-sum a t)))
          (sym (Fiber.π-compose a (≃∙map (LE.step (count + t))) (Ω→ target) (R.P.product x y))
           ∙ sym (Target.product x y)
           ∙ cong (λ pairing → Integral.At.product X Y low pairing n j x y) (square ∙ factorization)
           ∙ LInput.product x y
           ∙ RInput.product (fst (πHom (suc n) left) x) y)
