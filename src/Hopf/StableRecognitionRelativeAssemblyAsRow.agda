{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeAssemblyAsRow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRelativeSmashSource as Source
import Hopf.StableRecognitionRelativeSmashPairing as Pairing
import Hopf.StableRecognitionFiberPathAsRow as PathRow

-- The original assembly changes the whole square's interchange face.
-- This module keeps that exact path-induced equivalence and compares
-- its complete fiber values with a composable row square.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  private
    module S = Source.At A B X Y f g

  module WithInterchange
    (δ : S.Q.α ∘∙ S.Q.av ≡ S.Q.β ∘∙ S.Q.bh)
    (agrees : Square.PointedSquare.commutes S.Q.square ≡ sym δ) where

    private
      module P = Pairing.At.WithInterchange A B X Y f g δ agrees

    row-path : Square.On.row-map S.Q.square ≡ Square.On.row-map P.target-square
    row-path i = Square.On.row-map (P.squares i)

    private
      module R = PathRow.At (Square.On.row-map S.Q.square)
        (Square.On.row-map P.target-square) row-path

    row-square = R.square

    value : (z : typ (Square.On.total-fiber S.Q.square))
      → fst (≃∙map P.comparison) z
        ≡ fst (Square.On.row-map row-square) z
    value z = cong (λ e → fst (≃∙map e) z) P.comparison-definition
      ∙ R.value z

    module Post {Z : Pointed₀}
      (out : Square.On.total-fiber P.target-square →∙ Z)
      (homogeneous : isHomogeneous Z) where

      comparison : P.assemble out
        ≡ out ∘∙ (Square.On.row-map row-square ∘∙ S.map)
      comparison = P.assembly-formula out
        ∙ →∙Homogeneous≡ homogeneous
          (funExt λ z → cong (fst out) (value (fst S.map z)))
