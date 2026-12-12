{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeSmashSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionSmashFiberSource as Source
import Hopf.StableRecognitionSmashFiberNaturality as First
import Hopf.StableRecognitionSmashFiberSecond as Second

-- An actual pointed map into the actual total fiber of the strict
-- smash square.  Every intermediate map is constructed in the preceding
-- modules; there is no cube-filler or naturality input left to supply.
-- The intermediate lower point corrections remain explicit.  Comparing
-- this choice with a standard relative product and its signed boundary
-- formula is deliberately a separate theorem.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module F = Source.StrictFiber A X f
  module G = Source.StrictFiber B Y g
  module U = Source.UnitSquare F.F G.F
  module Q = Source.StrictSquare A B X Y f g

  module ExtendSecond = Second.Codomain F.F G.F Unit* Unit* Y
    (λ _ → tt*) (λ _ → tt*) (λ _ → g (pt B))
  module ExtendFirst = First.FirstComposition F.F G.F Unit* X Y
    (λ _ → tt*) (λ _ → f (pt A)) (λ _ → g (pt B))
  module Null = Source.FiberSquarePath A B X Y f g
  module RestrictFirst = First.FirstComposition F.F G.F (typ A) X Y
    fst f (λ y → g (fst y))
  module RestrictSecond = Second.Domain A G.F (typ B) X Y f fst g

  constant-stage : (F.F ⋀∙ G.F)
    →∙ Square.On.total-fiber Null.After.square
  constant-stage = ExtendFirst.extend ∘∙ (ExtendSecond.map ∘∙ U.into-total-fiber)

  null-stage : (F.F ⋀∙ G.F)
    →∙ Square.On.total-fiber Null.Before.square
  null-stage = ≃∙map (invEquiv∙ Null.total-fibers) ∘∙ constant-stage

  map : (F.F ⋀∙ G.F) →∙ Square.On.total-fiber Q.square
  map = RestrictSecond.map ∘∙ (RestrictFirst.restrict ∘∙ null-stage)
