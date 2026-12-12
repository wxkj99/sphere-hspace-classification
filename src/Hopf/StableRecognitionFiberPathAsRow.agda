{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiberPathAsRow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionFiberCollapseNormalization as Transport

-- Turn the actual path-induced fiber equivalence into an ordinary
-- pointed square, retaining its complete path coordinate.  The
-- pointed equality is asserted after a homogeneous target, where it
-- is needed by the original relative product.
module At {A B : Pointed₀} (f g : A →∙ B) (h : f ≡ g) where

  face : g ∘∙ idfun∙ A ≡ idfun∙ B ∘∙ f
  face = ∘∙-idˡ g ∙ sym h ∙ sym (∘∙-idʳ f)

  square : Square.PointedSquare A B A B
  Square.PointedSquare.top square = f
  Square.PointedSquare.bottom square = g
  Square.PointedSquare.left square = idfun∙ A
  Square.PointedSquare.right square = idfun∙ B
  Square.PointedSquare.commutes square = face

  path-map : fiber∙ f →∙ fiber∙ g
  path-map = ≃∙map (Square.pointed-path-equivalence (cong fiber∙ h))

  face-value : (a : typ A)
    → Square.On.homotopy square a ≡ sym (λ i → fst (h i) a)
  face-value a = cong-∙ (λ k → fst k a) (∘∙-idˡ g)
      (sym h ∙ sym (∘∙-idʳ f))
    ∙ cong (refl ∙_) (cong-∙ (λ k → fst k a) (sym h) (sym (∘∙-idʳ f)))
    ∙ sym (lUnit _)
    ∙ sym (rUnit _)

  value : (z : typ (fiber∙ f))
    → fst path-map z ≡ fst (Square.On.row-map square) z
  value (a , p) = Transport.fiber-path-value f h (a , p)
    ∙ ΣPathP (refl , cong₂ _∙_ (sym (face-value a)) (rUnit p))

  module Post {Z : Pointed₀} (out : fiber∙ g →∙ Z)
    (homogeneous : isHomogeneous Z) where

    comparison : out ∘∙ path-map ≡ out ∘∙ Square.On.row-map square
    comparison = →∙Homogeneous≡ homogeneous
      (funExt λ z → cong (fst out) (value z))
