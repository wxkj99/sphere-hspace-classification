{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeSmashPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRelativeSmashSource as Source

-- This small assembly lemma does not unfold a Whitehead cup lift while
-- comparing the two orientations of the strict smash square.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module S = Source.At A B X Y f g

  module WithInterchange
    (δ : S.Q.α ∘∙ S.Q.av ≡ S.Q.β ∘∙ S.Q.bh)
    (agrees : Square.PointedSquare.commutes S.Q.square ≡ sym δ) where

    target-square : Square.PointedSquare S.Q.U S.Q.V S.Q.W S.Q.T
    Square.PointedSquare.top target-square = S.Q.av
    Square.PointedSquare.bottom target-square = S.Q.β
    Square.PointedSquare.left target-square = S.Q.bh
    Square.PointedSquare.right target-square = S.Q.α
    Square.PointedSquare.commutes target-square = sym δ

    squares : S.Q.square ≡ target-square
    Square.PointedSquare.top (squares _) = S.Q.av
    Square.PointedSquare.bottom (squares _) = S.Q.β
    Square.PointedSquare.left (squares _) = S.Q.bh
    Square.PointedSquare.right (squares _) = S.Q.α
    Square.PointedSquare.commutes (squares t) = agrees t

    abstract
      comparison : Square.On.total-fiber S.Q.square
        ≃∙ Square.On.total-fiber target-square
      comparison = Square.pointed-path-equivalence
        (cong Square.On.total-fiber squares)

      comparison-definition : comparison ≡ Square.pointed-path-equivalence
        (cong Square.On.total-fiber squares)
      comparison-definition = refl

      assemble : {Z : Pointed₀}
        → (Square.On.total-fiber target-square →∙ Z)
        → (fiber∙ S.F.f∙ ⋀∙ fiber∙ S.G.f∙) →∙ Z
      assemble target = target ∘∙ (≃∙map comparison ∘∙ S.map)

      assembly-formula : {Z : Pointed₀}
        (target : Square.On.total-fiber target-square →∙ Z)
        → assemble target ≡ target ∘∙ (≃∙map comparison ∘∙ S.map)
      assembly-formula target = refl
