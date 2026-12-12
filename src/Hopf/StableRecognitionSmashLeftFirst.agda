{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashLeftFirst where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedFiberSquareProjection as Projection
import Hopf.StableRecognitionDoubleFiberLeftProjection as Left
import Hopf.StableRecognitionSmashFiberNaturality as First

module At (A₀ B : Pointed₀) (A X Y : Type)
  (h : typ A₀ → A) (f : A → X) (g : typ B → Y) where
  module P = First.FirstComposition A₀ B A X Y h f g

  row-first : (z : typ (fiber∙ P.C.av))
    → cong fst (P.row-composition z) ≡ P.composite-left (fst z)
  row-first z = cong-∙ fst _ _ ∙ sym (rUnit _)

  extend-square : Square.PointedSquare P.H.U P.H.W P.C.U P.C.W
  Square.PointedSquare.top extend-square = P.H.bh
  Square.PointedSquare.bottom extend-square = P.C.bh
  Square.PointedSquare.left extend-square = idfun∙ P.H.U
  Square.PointedSquare.right extend-square = P.F.bh
  Square.PointedSquare.commutes extend-square = ΣPathP (funExt P.composite-left , refl)

  restrict-square : Square.PointedSquare P.C.U P.C.W P.F.U P.F.W
  Square.PointedSquare.top restrict-square = P.C.bh
  Square.PointedSquare.bottom restrict-square = P.F.bh
  Square.PointedSquare.left restrict-square = P.H.bh
  Square.PointedSquare.right restrict-square = idfun∙ P.C.W
  Square.PointedSquare.commutes restrict-square =
    ΣPathP (funExt (λ z → sym (P.composite-left z)) , refl)

  extend-point = snd (Square.On.row-map P.F.square)
  restrict-point = refl {x = pt (fiber∙ P.F.β)}

  extend-left : (face : P.ExtendChoices.Face extend-point)
    (z : typ (Square.On.total-fiber P.H.square))
    → Left.coordinate P.C.square
        (fst (Square.On.row-map (P.ExtendChoices.square (extend-point , face))) z)
      ≡ fst (Square.On.row-map extend-square) (Left.coordinate P.H.square z)
  extend-left face (z , q) = ΣPathP (refl , cong-∙ fst _ _
    ∙ cong₂ _∙_ (row-first z)
      (cong-∙ fst _ _
        ∙ cong (cong (fst P.F.bh) (cong fst q) ∙_)
          (Projection.On.row-point-first P.F.square)))

  restrict-left : (face : P.RestrictChoices.Face restrict-point)
    (z : typ (Square.On.total-fiber P.C.square))
    → Left.coordinate P.F.square
        (fst (Square.On.row-map (P.RestrictChoices.square (restrict-point , face))) z)
      ≡ fst (Square.On.row-map restrict-square) (Left.coordinate P.C.square z)
  restrict-left face (z , q) = ΣPathP (refl , cong-∙ fst (sym (P.row-composition z)) (q ∙ refl)
    ∙ cong₂ _∙_ (cong sym (row-first z)) (cong-∙ fst _ _))
