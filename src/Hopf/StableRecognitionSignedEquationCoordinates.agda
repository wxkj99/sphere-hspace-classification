{-# OPTIONS --safe #-}
module Hopf.StableRecognitionSignedEquationCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear using (sign; sign-natural)
open import Hopf.StableRecognitionCharacteristicTwoWindowTransfer using (Signs; Equation)
open import Hopf.StableRecognitionFiniteComparison using (Injective)

-- A genuine injective linear map reflects a signed three-term
-- equation.  No exponent-two hypothesis is used on either module.
module At {ℓ : Level} {R : Ring ℓ} {A B : LeftModule R ℓ}
  (f : LeftModuleHom A B) (injective : Injective (fst f)) where
  private
    module A = LeftModuleStr (snd A)
    module B = LeftModuleStr (snd B)

  reflect : (σ : Signs) (x y z : fst A)
    → Equation B σ (fst f x) (fst f y) (fst f z) → Equation A σ x y z
  reflect σ x y z equation = injective _ _
    (sign-natural (Signs.result σ) f x
     ∙ equation
     ∙ sym (IsLeftModuleHom.pres+ (snd f) _ _
       ∙ cong₂ B._+_ (sign-natural (Signs.left σ) f y)
           (sign-natural (Signs.right σ) f z)))
