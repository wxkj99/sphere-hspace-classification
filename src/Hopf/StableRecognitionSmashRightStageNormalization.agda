{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashRightStageNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (Σ-contractSnd)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionSmashFiberSource as Smash
import Hopf.StableRecognitionSmashNullSquareOrder as Order
import Hopf.StableRecognitionSmashOneFiberTransport as Transport
import Hopf.StableRecognitionSmashNullSquareSplit as Split
import Hopf.StableRecognitionDoubleFiberTopProjection as Top

-- At this intermediate stage the first codomain is Unit.  The bottom
-- fiber is therefore genuinely contractible, so its full fourth cell
-- is determined by the complete top fiber.  This argument is not made
-- for the final smash square, whose bottom fiber need not be so.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module O = Order.At A B X Y f g
  module S = O.S
  module U = Smash.StrictSquare S.F.F S.G.F Unit* Y
    (λ _ → tt*) (λ y → g (fst y))
  module C = Smash.StrictSquare S.F.F S.G.F Unit* Y
    (λ _ → tt*) (λ _ → g (pt B))
  module T = Transport.At S.F.F B Y g

  bottom-contractible : isContr (typ (fiber∙ U.β))
  bottom-contractible = isContrΣ (Smash.smash-left-unit-contractible S.G.F)
    (λ z → isContr→isContrPath (Smash.smash-left-unit-contractible U.Y∙)
      (fst U.β z) (pt U.T))

  projection-equivalence : typ (Square.On.total-fiber U.square) ≃ typ (fiber∙ U.av)
  projection-equivalence = Σ-contractSnd λ z → isContr→isContrPath bottom-contractible
    (fst (Square.On.row-map U.square) z) (pt (fiber∙ U.β))

  projection-pointed : Square.On.total-fiber U.square ≃∙ fiber∙ U.av
  projection-pointed = projection-equivalence , refl

  squares : U.square ≡ C.square
  squares i = Smash.StrictSquare.square S.F.F S.G.F Unit* Y
    (λ _ → tt*) (λ y → snd y i)

  top-value : (z : typ (S.F.F ⋀∙ S.G.F))
    → fst (fst O.right-stage z) ≡ fst T.before z
  top-value z = Top.top-inverse-path U.square squares
      (fst (S.ExtendSecond.map ∘∙ S.U.into-total-fiber) z)
    ∙ cong (fst (Split.inverse-map (cong T.family T.null)))
      (S.ExtendSecond.map-top (fst S.U.into-total-fiber z)
       ∙ cong (fst (Square.On.row-map T.E.top-square)) (S.U.into-top z))

  canonical : S.F.F ⋀∙ S.G.F →∙ Square.On.total-fiber U.square
  canonical = ≃∙map (invEquiv∙ projection-pointed) ∘∙ T.before

  full-value : (z : typ (S.F.F ⋀∙ S.G.F))
    → fst O.right-stage z ≡ fst canonical z
  full-value z = sym (retEq projection-equivalence (fst O.right-stage z))
    ∙ cong (invEq projection-equivalence) (top-value z)

  remaining : Square.On.total-fiber U.square →∙ Square.On.total-fiber S.Q.square
  remaining = S.RestrictSecond.map ∘∙
    (S.RestrictFirst.restrict ∘∙ (O.left-back ∘∙ O.before-extension))

  -- This is an equality of entire original source values.  It retains
  -- the original final restrictions and the original first null path;
  -- the remaining Fubini comparison is now a first-variable problem.
  source-value : (z : typ (S.F.F ⋀∙ S.G.F))
    → fst S.map z ≡ fst remaining (fst canonical z)
  source-value z = cong
      (λ h → fst S.RestrictSecond.map (fst S.RestrictFirst.restrict (fst h z)))
      O.reordered-null-stage
    ∙ cong (fst remaining) (full-value z)

  module Post (Z : Pointed₀) (homogeneous : isHomogeneous Z)
    (out : Square.On.total-fiber S.Q.square →∙ Z) where
    comparison : out ∘∙ S.map ≡ out ∘∙ (remaining ∘∙ canonical)
    comparison = →∙Homogeneous≡ homogeneous (funExt λ z → cong (fst out) (source-value z))
