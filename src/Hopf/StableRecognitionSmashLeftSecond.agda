{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashLeftSecond where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedFiberSquareProjection as Projection
import Hopf.StableRecognitionDoubleFiberLeftProjection as Left
import Hopf.StableRecognitionSmashFiberSecond as Second

module Codomain (A B : Pointed₀) (X Y Z : Type)
  (f : typ A → X) (g : typ B → Y) (k : Y → Z) where
  module P = Second.Codomain A B X Y Z f g k

  row-first : (z : typ (fiber∙ P.S.av))
    → cong fst (P.row-homotopy z) ≡ refl
  row-first z = cong-∙ fst _ _
    ∙ cong (refl ∙_) (cong-∙ fst _ _)
    ∙ sym (lUnit _) ∙ sym (lUnit refl)

  standard-point = snd (Square.On.row-map P.bottom-square)

  left-formula : (face : P.Choices.Face standard-point)
    (z : typ (Square.On.total-fiber P.S.square))
    → Left.coordinate P.T.square
        (fst (Square.On.row-map (P.Choices.square (standard-point , face))) z)
      ≡ Left.coordinate P.S.square z
  left-formula face (z , q) = ΣPathP (refl , cong-∙ fst _ _
    ∙ cong₂ _∙_ (row-first z)
      (cong-∙ fst _ _
        ∙ cong (cong fst q ∙_) (Projection.On.row-point-first P.bottom-square))
    ∙ sym (lUnit _) ∙ sym (rUnit (cong fst q)))

module Domain (A B₀ : Pointed₀) (B X Y : Type)
  (f : typ A → X) (h : typ B₀ → B) (g : B → Y) where
  module P = Second.Domain A B₀ B X Y f h g

  row-first : (z : typ (fiber∙ P.S.av))
    → cong fst (P.row-homotopy z) ≡ sym (P.K.interchange (fst z))
  row-first z = cong-∙ fst _ _
    ∙ cong (refl ∙_) (cong-∙ fst _ _)
    ∙ sym (lUnit _) ∙ sym (rUnit _)

  left-square : Square.PointedSquare P.S.U P.S.W P.T.U P.T.W
  Square.PointedSquare.top left-square = P.S.bh
  Square.PointedSquare.bottom left-square = P.T.bh
  Square.PointedSquare.left left-square = P.K.av
  Square.PointedSquare.right left-square = P.K.β
  Square.PointedSquare.commutes left-square = sym (Square.PointedSquare.commutes P.K.square)

  standard-point = snd (Square.On.row-map P.bottom-square)

  left-formula : (face : P.Choices.Face standard-point)
    (z : typ (Square.On.total-fiber P.S.square))
    → Left.coordinate P.T.square
        (fst (Square.On.row-map (P.Choices.square (standard-point , face))) z)
      ≡ fst (Square.On.row-map left-square) (Left.coordinate P.S.square z)
  left-formula face (z , q) = ΣPathP (refl , cong-∙ fst _ _
    ∙ cong₂ _∙_ (row-first z)
      (cong-∙ fst _ _
        ∙ cong (cong (fst P.K.β) (cong fst q) ∙_)
          (Projection.On.row-point-first P.bottom-square)))
