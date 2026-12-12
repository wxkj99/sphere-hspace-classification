{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeAssemblyJoint where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRelativeSmashPairing as Assembly
import Hopf.StableRecognitionDoubleFiberJointProjection as Joint

module At (A B : Pointed₀) (X Y : Type) (f : typ A → X) (g : typ B → Y) where
  module P = Assembly.At A B X Y f g
  module S = P.S

  module WithInterchange
    (δ : S.Q.α ∘∙ S.Q.av ≡ S.Q.β ∘∙ S.Q.bh)
    (agrees : Square.PointedSquare.commutes S.Q.square ≡ sym δ) where
    module E = P.WithInterchange δ agrees

    joint-formula : (z : typ (Square.On.total-fiber S.Q.square))
      → Joint.coordinate E.target-square (fst (≃∙map E.comparison) z)
        ≡ Joint.coordinate S.Q.square z
    joint-formula z = cong
        (λ e → Joint.coordinate E.target-square (fst (≃∙map e) z)) E.comparison-definition
      ∙ Joint.joint-path S.Q.square E.squares z
      ∙ cong (λ e → fst (≃∙map e) (Joint.coordinate S.Q.square z))
        (JRefl (λ Q _ → Joint.joint S.Q.square ≃∙ Q)
          (idEquiv (typ (Joint.joint S.Q.square)) , refl))
