{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionSubmoduleProduct where

-- Long representatives cover the actual cycle submodules. A single
-- restriction square into the initial ambient modules constructs the
-- cycle product. Faithfulness of the target inclusion proves all
-- representative independence; no choice of lifts is made.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowTransfer using (KernelRespect)
open import Hopf.StableRecognitionFiniteComparison using (Injective)
import Hopf.StableRecognitionSurjectiveDescent as Cover
import Hopf.StableRecognitionSurjectiveBilinearDescent as Descent

module FromRestriction {ℓ : Level} {R : Ring ℓ}
  {A B C ZA ZB ZC OA OB OC : LeftModule R ℓ}
  (f : LeftModuleHom A ZA) (f-onto : isSurjection (fst f))
  (g : LeftModuleHom B ZB) (g-onto : isSurjection (fst g))
  (h : LeftModuleHom C ZC)
  (i : LeftModuleHom ZA OA) (j : LeftModuleHom ZB OB) (k : LeftModuleHom ZC OC)
  (faithful : Injective (fst k))
  (raw : Bilinear A B C) (initial : Bilinear OA OB OC)
  (restriction : ∀ x y → fst k (fst h (Bilinear.value raw x y))
    ≡ Bilinear.value initial (fst i (fst f x)) (fst j (fst g y))) where
  private
    module ZC = LeftModuleStr (snd ZC)
    module OC = LeftModuleStr (snd OC)
    module F = Cover.Cover f f-onto
    module G = Cover.Cover g g-onto

  kernels : KernelRespect f g h raw
  kernels .KernelRespect.left x vanishes y = faithful _ _
    (restriction x y
      ∙ cong (λ z → Bilinear.value initial z (fst j (fst g y)))
          (cong (fst i) vanishes ∙ IsLeftModuleHom.pres0 (snd i))
      ∙ IsLeftModuleHom.pres0 (Bilinear.left initial (fst j (fst g y)))
      ∙ sym (IsLeftModuleHom.pres0 (snd k)))
  kernels .KernelRespect.right y vanishes x = faithful _ _
    (restriction x y
      ∙ cong (Bilinear.value initial (fst i (fst f x)))
          (cong (fst j) vanishes ∙ IsLeftModuleHom.pres0 (snd j))
      ∙ IsLeftModuleHom.pres0 (Bilinear.right initial (fst i (fst f x)))
      ∙ sym (IsLeftModuleHom.pres0 (snd k)))

  private
    module Lifted = Descent.Both f f-onto g g-onto (Descent.postcompose raw h)
      (KernelRespect.left kernels) (KernelRespect.right kernels)

  product : Bilinear ZA ZB ZC
  product = Lifted.product

  on-representatives : ∀ x y
    → Bilinear.value product (fst f x) (fst g y) ≡ fst h (Bilinear.value raw x y)
  on-representatives = Lifted.on-representatives

  underlying-product : ∀ x y → fst k (Bilinear.value product x y)
    ≡ Bilinear.value initial (fst i x) (fst j y)
  underlying-product = F.elimProp (λ _ → isPropΠ (λ _ → OC.is-set _ _))
    (λ x → G.elimProp (λ _ → OC.is-set _ _)
      (λ y → cong (fst k) (on-representatives x y) ∙ restriction x y))

  -- Any other product with the same initial value is equal pointwise.
  -- This is the algebraic reason that changing the length need not
  -- create independent kernel or representative choices.
  unique : (other : Bilinear ZA ZB ZC)
    → (∀ x y → fst k (Bilinear.value other x y)
      ≡ Bilinear.value initial (fst i x) (fst j y))
    → ∀ x y → Bilinear.value other x y ≡ Bilinear.value product x y
  unique other value x y = faithful _ _ (value x y ∙ sym (underlying-product x y))
