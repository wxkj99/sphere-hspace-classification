{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashSourceCorrectionProjections where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedFiberSquareProjection as Projection
import Hopf.StableRecognitionBasedCorrectionProjection as Correction
import Hopf.StableRecognitionSmashFiberNaturality as First
import Hopf.StableRecognitionSmashFiberSecond as Second
import Hopf.StableRecognitionSmashLeftFirst as FirstValue
import Hopf.StableRecognitionSmashLeftSecond as SecondValue

private
  three-zero : {X : Type} {x : X} (p q r : x ≡ x)
    → p ≡ refl → q ≡ refl → r ≡ refl
    → sym p ∙ (sym q ∙ r) ≡ refl
  three-zero p q r p₀ q₀ r₀ =
    cong₃ (λ p q r → sym p ∙ (sym q ∙ r)) p₀ q₀ r₀
    ∙ sym (lUnit _) ∙ sym (lUnit refl)

  row-composite-first : {A B C D E : Pointed₀}
    (S : Square.PointedSquare A B C D)
    (u : E →∙ fiber∙ (Square.PointedSquare.top S))
    → cong fst (snd (Square.On.row-map S ∘∙ u))
      ≡ cong (fst (Square.PointedSquare.left S)) (cong fst (snd u))
        ∙ snd (Square.PointedSquare.left S)
  row-composite-first S u = cong-∙ fst
      (cong (fst (Square.On.row-map S)) (snd u))
      (snd (Square.On.row-map S))
    ∙ cong (cong (fst (Square.PointedSquare.left S)) (cong fst (snd u)) ∙_)
      (Projection.On.row-point-first S)

module FirstVariable (A₀ B : Pointed₀) (A X Y : Type)
  (h : typ A₀ → A) (f : A → X) (g : typ B → Y) where
  private
    module P = First.FirstComposition A₀ B A X Y h f g
    module V = FirstValue.At A₀ B A X Y h f g
    module E = Correction.Complete (Square.On.row-map P.H.square)
      (Square.On.row-map P.C.square) (idfun∙ (fiber∙ P.H.av))
      (fst (Square.On.row-map P.F.square)) P.row-composition
    module R = Correction.Complete (Square.On.row-map P.C.square)
      (Square.On.row-map P.F.square) (Square.On.row-map P.H.square)
      (λ z → z) (λ z → sym (P.row-composition z))

  extend-first : cong fst P.Extend.correction ≡ refl
  extend-first = E.projection fst ∙ three-zero _ _ _
    (cong (cong (fst P.F.bh)) (Projection.On.row-point-first P.H.square))
    (V.row-first (pt (fiber∙ P.C.av)))
    (row-composite-first P.C.square (idfun∙ (fiber∙ P.H.av)) ∙ sym (rUnit refl))

  restrict-first : cong fst P.Restrict.correction ≡ refl
  restrict-first = R.projection fst ∙ three-zero _ _ _
    (Projection.On.row-point-first P.C.square)
    (cong sym (V.row-first (pt (fiber∙ P.C.av))))
    (row-composite-first P.F.square (Square.On.row-map P.H.square)
      ∙ cong (λ p → cong (fst P.F.bh) p ∙ refl)
        (Projection.On.row-point-first P.H.square)
      ∙ sym (rUnit refl))

module SecondCodomain (A B : Pointed₀) (X Y Z : Type)
  (f : typ A → X) (g : typ B → Y) (k : Y → Z) where
  private
    module P = Second.Codomain A B X Y Z f g k
    module V = SecondValue.Codomain A B X Y Z f g k
    module E = Correction.Complete (Square.On.row-map P.S.square)
      (Square.On.row-map P.T.square) (Square.On.row-map P.top-square)
      (fst (Square.On.row-map P.bottom-square)) P.row-homotopy

  correction-first : cong fst P.Complete.correction ≡ refl
  correction-first = E.projection fst ∙ three-zero _ _ _
    (Projection.On.row-point-first P.S.square)
    (V.row-first (pt (fiber∙ P.S.av)))
    (row-composite-first P.T.square (Square.On.row-map P.top-square)
      ∙ cong (λ p → cong (fst P.T.bh) p ∙ refl)
        (Projection.On.row-point-first P.top-square)
      ∙ sym (rUnit refl))

module SecondDomain (A B₀ : Pointed₀) (B X Y : Type)
  (f : typ A → X) (h : typ B₀ → B) (g : B → Y) where
  private
    module P = Second.Domain A B₀ B X Y f h g
    module V = SecondValue.Domain A B₀ B X Y f h g
    module E = Correction.Complete (Square.On.row-map P.S.square)
      (Square.On.row-map P.T.square) (Square.On.row-map P.top-square)
      (fst (Square.On.row-map P.bottom-square)) P.row-homotopy

  correction-first : cong fst P.Complete.correction ≡ refl
  correction-first = E.projection fst ∙ three-zero _ _ _
    (cong (cong (fst P.K.β)) (Projection.On.row-point-first P.S.square))
    (V.row-first (pt (fiber∙ P.S.av)))
    (row-composite-first P.T.square (Square.On.row-map P.top-square)
      ∙ cong (λ p → cong (fst P.T.bh) p ∙ refl)
        (Projection.On.row-point-first P.top-square)
      ∙ sym (rUnit refl))
