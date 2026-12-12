{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPointedSquareComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRawFiberSquares as Raw

private
  cong-five : {X Y : Type} (f : X → Y)
    {x₀ x₁ x₂ x₃ x₄ x₅ : X}
    (p₁ : x₀ ≡ x₁) (p₂ : x₁ ≡ x₂) (p₃ : x₂ ≡ x₃)
    (p₄ : x₃ ≡ x₄) (p₅ : x₄ ≡ x₅)
    → cong f (p₁ ∙ p₂ ∙ p₃ ∙ p₄ ∙ p₅)
      ≡ cong f p₁ ∙ cong f p₂ ∙ cong f p₃ ∙ cong f p₄ ∙ cong f p₅
  cong-five f p₁ p₂ p₃ p₄ p₅ = cong-∙ f p₁ _
    ∙ cong (cong f p₁ ∙_) (cong-∙ f p₂ _)
    ∙ cong (λ t → cong f p₁ ∙ cong f p₂ ∙ t) (cong-∙ f p₃ _)
    ∙ cong (λ t → cong f p₁ ∙ cong f p₂ ∙ cong f p₃ ∙ t)
      (cong-∙ f p₄ p₅)

-- Composition retains the prescribed POINTED faces.  Its value law
-- compares complete fiber values, including their path coordinate.
module At {A B C D E F : Pointed₀}
  (S : Square.PointedSquare A B C D)
  (bottom : E →∙ F) (left : C →∙ E) (right : D →∙ F)
  (commutes : bottom ∘∙ left ≡ right ∘∙ Square.PointedSquare.bottom S) where

  T : Square.PointedSquare C D E F
  Square.PointedSquare.top T = Square.PointedSquare.bottom S
  Square.PointedSquare.bottom T = bottom
  Square.PointedSquare.left T = left
  Square.PointedSquare.right T = right
  Square.PointedSquare.commutes T = commutes

  private
    module S = Square.PointedSquare S
    module T = Square.PointedSquare T

  face : T.bottom ∘∙ (T.left ∘∙ S.left)
    ≡ (T.right ∘∙ S.right) ∘∙ S.top
  face = sym (∘∙-assoc T.bottom T.left S.left)
    ∙ cong (_∘∙ S.left) T.commutes
    ∙ ∘∙-assoc T.right S.bottom S.left
    ∙ cong (T.right ∘∙_) S.commutes
    ∙ sym (∘∙-assoc T.right S.right S.top)

  composite : Square.PointedSquare A B E F
  Square.PointedSquare.top composite = S.top
  Square.PointedSquare.bottom composite = T.bottom
  Square.PointedSquare.left composite = T.left ∘∙ S.left
  Square.PointedSquare.right composite = T.right ∘∙ S.right
  Square.PointedSquare.commutes composite = face

  face-value : (a : typ A)
    → Square.On.homotopy composite a
      ≡ Square.On.homotopy T (fst S.left a)
        ∙ cong (fst T.right) (Square.On.homotopy S a)
  face-value a = cong-five (λ h → fst h a)
      (sym (∘∙-assoc T.bottom T.left S.left))
      (cong (_∘∙ S.left) T.commutes)
      (∘∙-assoc T.right S.bottom S.left)
      (cong (T.right ∘∙_) S.commutes)
      (sym (∘∙-assoc T.right S.right S.top))
    ∙ sym (lUnit _)
    ∙ cong (Square.On.homotopy T (fst S.left a) ∙_)
      (sym (lUnit _) ∙ sym (rUnit _))

  data-path : Raw.of-square composite
    ≡ Raw.compose (Raw.of-square S) (Raw.of-square T)
  Raw.Data.upper (data-path _) = fst T.left ∘ fst S.left
    where open import Cubical.Foundations.Function using (_∘_)
  Raw.Data.lower (data-path _) = T.right ∘∙ S.right
  Raw.Data.homotopy (data-path i) a = face-value a i

  value : (z : typ (fiber∙ S.top))
    → fst (Square.On.row-map composite) z
      ≡ fst (Square.On.row-map T) (fst (Square.On.row-map S) z)
  value z = cong (λ d → Raw.map d z) data-path
    ∙ Raw.composition (Raw.of-square S) (Raw.of-square T) z

  module Post {Z : Pointed₀} (out : fiber∙ T.bottom →∙ Z)
    (homogeneous : isHomogeneous Z) where

    comparison : out ∘∙ Square.On.row-map composite
      ≡ out ∘∙ (Square.On.row-map T ∘∙ Square.On.row-map S)
    comparison = →∙Homogeneous≡ homogeneous
      (funExt λ z → cong (fst out) (value z))
