{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeSmashSourceNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Cubical.HITs.Truncation as Tr
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRelativeSmashSource as Source

-- Normalize the four actual source maps together, retaining every
-- supplied ordinary row homotopy.  Only four individual point faces
-- are inputs here; their existence for the actual Whitehead towers is
-- supplied separately by the row-fiber connectivity theorem.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module S = Source.At A B X Y f g
  module E₁ = S.ExtendFirst.ExtendChoices
  module E₂ = S.ExtendSecond.Choices
  module R₁ = S.RestrictFirst.RestrictChoices
  module R₂ = S.RestrictSecond.Choices

  extend-first-point = snd (Square.On.row-map S.ExtendFirst.F.square)
  extend-second-point = snd (Square.On.row-map S.ExtendSecond.bottom-square)
  restrict-first-point = refl {x = pt (fiber∙ S.RestrictFirst.F.β)}
  restrict-second-point = snd (Square.On.row-map S.RestrictSecond.bottom-square)

  FirstExtendFace SecondExtendFace FirstRestrictFace SecondRestrictFace : Type
  FirstExtendFace = E₁.Face extend-first-point
  SecondExtendFace = E₂.Face extend-second-point
  FirstRestrictFace = R₁.Face restrict-first-point
  SecondRestrictFace = R₂.Face restrict-second-point

  Faces : Type
  Faces = FirstExtendFace × SecondExtendFace × FirstRestrictFace × SecondRestrictFace

  extend-first : FirstExtendFace → Square.On.total-fiber S.ExtendFirst.H.square
    →∙ Square.On.total-fiber S.ExtendFirst.C.square
  extend-first face = Square.On.row-map (E₁.square (extend-first-point , face))

  extend-second : SecondExtendFace → Square.On.total-fiber S.ExtendSecond.S.square
    →∙ Square.On.total-fiber S.ExtendSecond.T.square
  extend-second face = Square.On.row-map (E₂.square (extend-second-point , face))

  restrict-first : FirstRestrictFace → Square.On.total-fiber S.RestrictFirst.C.square
    →∙ Square.On.total-fiber S.RestrictFirst.F.square
  restrict-first face = Square.On.row-map (R₁.square (restrict-first-point , face))

  restrict-second : SecondRestrictFace → Square.On.total-fiber S.RestrictSecond.S.square
    →∙ Square.On.total-fiber S.RestrictSecond.T.square
  restrict-second face = Square.On.row-map (R₂.square (restrict-second-point , face))

  normalized-source : Faces → (S.F.F ⋀∙ S.G.F) →∙ Square.On.total-fiber S.Q.square
  normalized-source (e₁ , e₂ , r₁ , r₂) = restrict-second r₂ ∘∙
    (restrict-first r₁ ∘∙
      (≃∙map (invEquiv∙ S.Null.total-fibers) ∘∙
        (extend-first e₁ ∘∙ (extend-second e₂ ∘∙ S.U.into-total-fiber))))

  normalization : (faces : Faces) → S.map ≡ normalized-source faces
  normalization (e₁ , e₂ , r₁ , r₂) = cong₂ _∘∙_
    (S.RestrictSecond.map-normalization (restrict-second-point , r₂))
    (cong₂ _∘∙_
      (S.RestrictFirst.restrict-normalization (restrict-first-point , r₁))
      (cong (≃∙map (invEquiv∙ S.Null.total-fibers) ∘∙_)
        (cong₂ _∘∙_
          (S.ExtendFirst.extend-normalization (extend-first-point , e₁))
          (cong (_∘∙ S.U.into-total-fiber)
            (S.ExtendSecond.map-normalization (extend-second-point , e₂))))))

  eliminate : Tr.∥ Faces ∥ 1 → {R : Type} → isProp R
    → ((faces : Faces) → S.map ≡ normalized-source faces → R) → R
  eliminate faces prop use = Tr.rec prop (λ fs → use fs (normalization fs)) faces
