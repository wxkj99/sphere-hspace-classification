{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFirstStagePasting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedSquareComposition as Compose
import Hopf.StableRecognitionFiberInversePathAsRow as Inverse
import Hopf.StableRecognitionSmashFiberNaturality as First
import Hopf.StableRecognitionSmashRightStageNormalization as Normal

-- Paste the ORIGINAL four first-variable operations as a pointed
-- square.  Every equality below concerns the complete fiber value.
-- This does not yet identify this square with the Fubini candidate.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module N = Normal.At A B X Y f g
  private
    module O = N.O
    module S = N.S
    module E = First.FirstComposition S.F.F S.G.F Unit* X Y
      (λ _ → tt*) (λ _ → f (pt A)) (λ y → g (fst y))
    module R = S.RestrictFirst
    module D = S.RestrictSecond

  row-null : Square.On.row-map S.Null.Before.square
    ≡ Square.On.row-map O.middle
  row-null i = Square.On.row-map (O.first-left i)

  private
    module I = Inverse.At (Square.On.row-map S.Null.Before.square)
      (Square.On.row-map O.middle) row-null

    extend-normalization : O.before-extension ≡ E.Extend.map
    extend-normalization = E.extend-normalization E.ExtendChoices.canonical-choice

    restrict-first-normalization : R.restrict ≡ R.Restrict.map
    restrict-first-normalization = R.restrict-normalization R.RestrictChoices.canonical-choice

    restrict-second-normalization : D.map ≡ D.Complete.map
    restrict-second-normalization = D.map-normalization D.Choices.canonical-choice

    module P₁ = Compose.At E.Extend.square
      (Square.PointedSquare.bottom I.square)
      (Square.PointedSquare.left I.square)
      (Square.PointedSquare.right I.square)
      (Square.PointedSquare.commutes I.square)

    module P₂ = Compose.At P₁.composite
      (Square.PointedSquare.bottom R.Restrict.square)
      (Square.PointedSquare.left R.Restrict.square)
      (Square.PointedSquare.right R.Restrict.square)
      (Square.PointedSquare.commutes R.Restrict.square)

    module P₃ = Compose.At P₂.composite
      (Square.PointedSquare.bottom D.Complete.square)
      (Square.PointedSquare.left D.Complete.square)
      (Square.PointedSquare.right D.Complete.square)
      (Square.PointedSquare.commutes D.Complete.square)

  square : Square.PointedSquare (fiber∙ N.U.av) (fiber∙ N.U.β)
    (fiber∙ S.Q.av) (fiber∙ S.Q.β)
  square = P₃.composite

  row-value : (z : typ (Square.On.total-fiber N.U.square))
    → fst (Square.On.row-map square) z ≡ fst N.remaining z
  row-value z = P₃.value z
    ∙ cong (fst D.Complete.map) (P₂.value z)
    ∙ cong (λ w → fst D.Complete.map (fst R.Restrict.map w)) (P₁.value z)
    ∙ cong (λ w → fst D.Complete.map (fst R.Restrict.map w))
        (sym (I.value (fst E.Extend.map z)))
    ∙ cong (λ h → fst D.Complete.map
        (fst R.Restrict.map (fst O.left-back (fst h z))))
        (sym extend-normalization)
    ∙ cong (λ h → fst D.Complete.map
        (fst h (fst O.left-back (fst O.before-extension z))))
        (sym restrict-first-normalization)
    ∙ cong (λ h → fst h
        (fst R.restrict (fst O.left-back (fst O.before-extension z))))
        (sym restrict-second-normalization)

  source-value : (z : typ (S.F.F ⋀∙ S.G.F))
    → fst S.map z
      ≡ fst (Square.On.row-map square) (fst N.canonical z)
  source-value z = N.source-value z ∙ sym (row-value (fst N.canonical z))
