{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFirstStageGenerator where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.Pushout.Base using (inr)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionSmashFirstStagePasting as Pasting
import Hopf.StableRecognitionSmashFiberGeneratorNaturality as Generator
import Hopf.StableRecognitionSmashOneFiberTransportValues as Values

private
  injective : {X Y : Type} (e : X ≃ Y) {x y : X}
    → fst e x ≡ fst e y → x ≡ y
  injective e {x} {y} p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

-- The complete starting value for the remaining first-variable
-- calculation.  Its final path is explicit and its part after
-- generator normalization depends only on y, not on the fiber x.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module P = Pasting.At A B X Y f g
  module N = P.N
  module S = N.S
  private
    module G = Generator.At S.F.F S.G.F Unit* Y
      (λ _ → tt*) (λ y → g (fst y))
    module V = Values.At S.F.F B Y g

  tail : (y : typ S.G.F)
    → G.target tt* y (snd y) ≡ pt (fiber∙ N.U.β)
  tail y = isContr→isProp N.bottom-contractible _ _

  standard : (x : typ S.F.F) (y : typ S.G.F)
    → typ (Square.On.total-fiber N.U.square)
  standard x y = G.source x y (snd y) , G.value x y (snd y) ∙ tail y

  canonical-generator : (x : typ S.F.F) (y : typ S.G.F)
    → fst N.canonical (inr (x , y)) ≡ standard x y
  canonical-generator x y = injective N.projection-equivalence
    (secEq N.projection-equivalence (fst N.T.before (inr (x , y)))
     ∙ V.before-generator x y)

  value : (x : typ S.F.F) (y : typ S.G.F)
    → fst S.map (inr (x , y))
      ≡ fst (Square.On.row-map P.square) (standard x y)
  value x y = P.source-value (inr (x , y))
    ∙ cong (fst (Square.On.row-map P.square)) (canonical-generator x y)
