{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiberInversePathAsRow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionFiberCollapseNormalization as Transport

-- Inverse transport is taken from the EXACT original path-induced
-- equivalence.  It is not replaced by transport along a reverse path
-- without proving a comparison.
module At {A B : Pointed₀} (f g : A →∙ B) (h : f ≡ g) where

  face : f ∘∙ idfun∙ A ≡ idfun∙ B ∘∙ g
  face = ∘∙-idˡ f ∙ h ∙ sym (∘∙-idʳ g)

  square : Square.PointedSquare A B A B
  Square.PointedSquare.top square = g
  Square.PointedSquare.bottom square = f
  Square.PointedSquare.left square = idfun∙ A
  Square.PointedSquare.right square = idfun∙ B
  Square.PointedSquare.commutes square = face

  inverse-path-map : fiber∙ g →∙ fiber∙ f
  inverse-path-map = ≃∙map
    (invEquiv∙ (Square.pointed-path-equivalence (cong fiber∙ h)))

  face-value : (a : typ A)
    → Square.On.homotopy square a ≡ (λ i → fst (h i) a)
  face-value a = cong-∙ (λ k → fst k a) (∘∙-idˡ f)
      (h ∙ sym (∘∙-idʳ g))
    ∙ cong (refl ∙_) (cong-∙ (λ k → fst k a) h (sym (∘∙-idʳ g)))
    ∙ sym (lUnit _)
    ∙ sym (rUnit _)

  value : (z : typ (fiber∙ g))
    → fst inverse-path-map z ≡ fst (Square.On.row-map square) z
  value (a , p) = Transport.fiber-inverse-path-value f h (a , p)
    ∙ ΣPathP (refl , cong₂ _∙_ (sym (face-value a)) (rUnit p))

  module Post {Z : Pointed₀} (out : fiber∙ f →∙ Z)
    (homogeneous : isHomogeneous Z) where

    comparison : out ∘∙ inverse-path-map ≡ out ∘∙ Square.On.row-map square
    comparison = →∙Homogeneous≡ homogeneous
      (funExt λ z → cong (fst out) (value z))
