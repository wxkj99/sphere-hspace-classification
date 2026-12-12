{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFirstStageWord where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.Pushout.Base using (inr)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionSmashFiberNaturality as First
import Hopf.StableRecognitionSmashFirstStageGenerator as Generator
import Hopf.StableRecognitionFiberCollapseNormalization as Path

-- The fourth coordinate of the ORIGINAL source is displayed as a
-- path word before the final second-variable restriction.  In
-- particular, neither of the completed-square point corrections is
-- silently dropped.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  private
    module G = Generator.At A B X Y f g
    module N = G.N
    module S = N.S
    module E = First.FirstComposition S.F.F S.G.F Unit* X Y
      (λ _ → tt*) (λ _ → f (pt A)) (λ y → g (fst y))
    module R = S.RestrictFirst

  null-value : (t : typ (fiber∙ N.U.av))
    → fst (Square.On.row-map S.Null.Before.square) t
      ≡ fst (Square.On.row-map N.O.middle) t
  null-value t i = fst (Square.On.row-map (N.O.first-left i)) t

  word : (t : typ (fiber∙ N.U.av))
    (q : fst (Square.On.row-map N.U.square) t ≡ pt (fiber∙ N.U.β))
    → fst (Square.On.row-map R.F.square)
        (fst (Square.On.row-map R.H.square) t)
      ≡ pt (fiber∙ R.F.β)
  word t q = sym (R.row-composition t) ∙
    ((null-value t ∙
      (E.row-composition t ∙
        (cong (fst (Square.On.row-map E.F.square)) q ∙ E.Extend.correction)))
     ∙ R.Restrict.correction)

  before : typ (Square.On.total-fiber N.U.square)
    → typ (Square.On.total-fiber R.F.square)
  before (t , q) = fst (Square.On.row-map R.H.square) t , word t q

  private
    extend-normalization : N.O.before-extension ≡ E.Extend.map
    extend-normalization = E.extend-normalization E.ExtendChoices.canonical-choice

    restrict-normalization : R.restrict ≡ R.Restrict.map
    restrict-normalization = R.restrict-normalization R.RestrictChoices.canonical-choice

  before-value : (z : typ (Square.On.total-fiber N.U.square))
    → fst R.restrict (fst N.O.left-back (fst N.O.before-extension z))
      ≡ before z
  before-value z = cong (λ h → fst R.restrict (fst N.O.left-back (fst h z)))
      extend-normalization
    ∙ cong (fst R.restrict)
      (Path.fiber-inverse-path-value
        (Square.On.row-map S.Null.Before.square) G.P.row-null
        (fst E.Extend.map z))
    ∙ cong (λ h → fst h
        (fst z , null-value (fst z) ∙ snd (fst E.Extend.map z)))
        restrict-normalization

  value : (x : typ S.F.F) (y : typ S.G.F)
    → fst S.map (inr (x , y))
      ≡ fst S.RestrictSecond.map (before (G.standard x y))
  value x y = N.source-value (inr (x , y))
    ∙ cong (fst N.remaining) (G.canonical-generator x y)
    ∙ cong (fst S.RestrictSecond.map) (before-value (G.standard x y))
