{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashActualJointSteps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionDoubleFiberJointProjection as Joint
import Hopf.StableRecognitionSmashFiberNaturality as First
import Hopf.StableRecognitionSmashFiberSecond as Second
import Hopf.StableRecognitionSmashLeftFirst as FV
import Hopf.StableRecognitionSmashLeftSecond as SV
import Hopf.StableRecognitionSmashSourceCorrectionProjections as Correction

-- These formulas use the ORIGINAL explicitly corrected maps.  No
-- point face is assumed or selected, even propositionally.  Their
-- joint coordinates preserve the same vertex throughout the proof.
module FirstVariable (A₀ B : Pointed₀) (A X Y : Type)
  (h : typ A₀ → A) (f : A → X) (g : typ B → Y) where
  module P = First.FirstComposition A₀ B A X Y h f g
  module V = FV.At A₀ B A X Y h f g
  module C = Correction.FirstVariable A₀ B A X Y h f g

  extend : typ (Joint.joint P.H.square) → typ (Joint.joint P.C.square)
  extend (a , p , q) = a , p , snd (fst (Square.On.row-map V.extend-square) (a , q))

  restrict : typ (Joint.joint P.C.square) → typ (Joint.joint P.F.square)
  restrict (a , p , q) = fst P.H.bh a ,
    snd (fst (Square.On.row-map P.H.square) (a , p)) ,
    snd (fst (Square.On.row-map V.restrict-square) (a , q))

  extend-natural : (z : typ (Square.On.total-fiber P.H.square))
    → Joint.coordinate P.C.square (fst P.extend z)
      ≡ extend (Joint.coordinate P.H.square z)
  extend-natural z@((a , p) , q) = cong (λ m → Joint.coordinate P.C.square (fst m z))
      (P.extend-normalization P.ExtendChoices.canonical-choice)
    ∙ (λ i → a , p ,
      (cong-∙ fst (P.row-composition (a , p))
        (cong (fst (Square.On.row-map P.F.square)) q ∙ P.Extend.correction)
       ∙ cong₂ _∙_ (V.row-first (a , p))
        (cong-∙ fst (cong (fst (Square.On.row-map P.F.square)) q) P.Extend.correction
         ∙ cong (cong (fst P.F.bh) (cong fst q) ∙_) C.extend-first)) i)

  restrict-natural : (z : typ (Square.On.total-fiber P.C.square))
    → Joint.coordinate P.F.square (fst P.restrict z)
      ≡ restrict (Joint.coordinate P.C.square z)
  restrict-natural z@((a , p) , q) = cong (λ m → Joint.coordinate P.F.square (fst m z))
      (P.restrict-normalization P.RestrictChoices.canonical-choice)
    ∙ (λ i → fst P.H.bh a , snd (fst (Square.On.row-map P.H.square) (a , p)) ,
      (cong-∙ fst (sym (P.row-composition (a , p))) (q ∙ P.Restrict.correction)
       ∙ cong₂ _∙_ (cong sym (V.row-first (a , p)))
        (cong-∙ fst q P.Restrict.correction
         ∙ cong (cong fst q ∙_) C.restrict-first)) i)

module SecondCodomain (A B : Pointed₀) (X Y Z : Type)
  (f : typ A → X) (g : typ B → Y) (k : Y → Z) where
  module P = Second.Codomain A B X Y Z f g k
  module V = SV.Codomain A B X Y Z f g k
  module C = Correction.SecondCodomain A B X Y Z f g k

  map : typ (Joint.joint P.S.square) → typ (Joint.joint P.T.square)
  map (a , p , q) = a , snd (fst (Square.On.row-map P.top-square) (a , p)) , q

  natural : (z : typ (Square.On.total-fiber P.S.square))
    → Joint.coordinate P.T.square (fst P.map z) ≡ map (Joint.coordinate P.S.square z)
  natural z@((a , p) , q) = cong (λ m → Joint.coordinate P.T.square (fst m z))
      (P.map-normalization P.Choices.canonical-choice)
    ∙ (λ i → a , snd (fst (Square.On.row-map P.top-square) (a , p)) ,
      (cong-∙ fst (P.row-homotopy (a , p))
        (cong (fst (Square.On.row-map P.bottom-square)) q ∙ P.Complete.correction)
       ∙ cong₂ _∙_ (V.row-first (a , p))
        (cong-∙ fst (cong (fst (Square.On.row-map P.bottom-square)) q) P.Complete.correction
         ∙ cong (cong fst q ∙_) C.correction-first)
       ∙ sym (lUnit _) ∙ sym (rUnit (cong fst q))) i)

module SecondDomain (A B₀ : Pointed₀) (B X Y : Type)
  (f : typ A → X) (h : typ B₀ → B) (g : B → Y) where
  module P = Second.Domain A B₀ B X Y f h g
  module V = SV.Domain A B₀ B X Y f h g
  module C = Correction.SecondDomain A B₀ B X Y f h g

  map : typ (Joint.joint P.S.square) → typ (Joint.joint P.T.square)
  map (a , p , q) = fst P.K.av a , snd (fst (Square.On.row-map P.top-square) (a , p)) ,
    snd (fst (Square.On.row-map V.left-square) (a , q))

  natural : (z : typ (Square.On.total-fiber P.S.square))
    → Joint.coordinate P.T.square (fst P.map z) ≡ map (Joint.coordinate P.S.square z)
  natural z@((a , p) , q) = cong (λ m → Joint.coordinate P.T.square (fst m z))
      (P.map-normalization P.Choices.canonical-choice)
    ∙ (λ i → fst P.K.av a , snd (fst (Square.On.row-map P.top-square) (a , p)) ,
      (cong-∙ fst (P.row-homotopy (a , p))
        (cong (fst (Square.On.row-map P.bottom-square)) q ∙ P.Complete.correction)
       ∙ cong₂ _∙_ (V.row-first (a , p))
        (cong-∙ fst (cong (fst (Square.On.row-map P.bottom-square)) q) P.Complete.correction
         ∙ cong (cong (fst P.K.β) (cong fst q) ∙_) C.correction-first)) i)
