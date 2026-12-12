{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashNullSquareOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionSmashFiberSource as Smash
import Hopf.StableRecognitionSmashFiberNaturality as First
import Hopf.StableRecognitionSmashNullSquareSplit as Split
import Hopf.StableRecognitionSmashOneFiberTransport as Transport

-- The other complete two-dimensional decomposition lets the original
-- g-then-f constant-stage order remain unchanged.  No interchange of
-- two independently completed extension squares is assumed.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module D = Split.At A B X Y f g
  module S = D.S
  private
    module N = S.Null

  middle : Square.PointedSquare N.Before.U N.Before.V N.Before.W N.Before.T
  middle = D.family i1 i0

  first-left : N.Before.square ≡ middle
  first-left i = D.family i i0

  second-right : middle ≡ N.After.square
  second-right i = D.family i1 i

  diagonal-split : N.squares ≡ first-left ∙ second-right
  diagonal-split = cong fst
    (compPath-unique refl first-left second-right
      (N.squares , (λ j i → D.family i (i ∧ j)))
      (first-left ∙ second-right , compPath-filler first-left second-right))

  left-back : Square.On.total-fiber middle →∙ Square.On.total-fiber N.Before.square
  left-back = Split.inverse-map (cong Square.On.total-fiber first-left)

  right-back : Square.On.total-fiber N.After.square →∙ Square.On.total-fiber middle
  right-back = Split.inverse-map (cong Square.On.total-fiber second-right)

  inverse-transport : ≃∙map (invEquiv∙ N.total-fibers)
    ≡ left-back ∘∙ right-back
  inverse-transport = cong (λ e → ≃∙map (invEquiv∙ e)) N.total-fibers-definition
    ∙ cong Split.inverse-map
      (cong (cong Square.On.total-fiber) diagonal-split
       ∙ cong-∙ Square.On.total-fiber first-left second-right)
    ∙ Split.inverse-composition
      (cong Square.On.total-fiber first-left) (cong Square.On.total-fiber second-right)

  null-stage-split : S.null-stage ≡ left-back ∘∙ (right-back ∘∙ S.constant-stage)
  null-stage-split = cong (_∘∙ S.constant-stage) inverse-transport
    ∙ ∘∙-assoc left-back right-back S.constant-stage

  unit-family target-family : (typ S.G.F → Y) → Pointed₀
  unit-family k = Square.On.total-fiber
    (Smash.StrictSquare.square S.F.F S.G.F Unit* Y (λ _ → tt*) k)
  target-family k = Square.On.total-fiber
    (Smash.StrictSquare.square S.F.F S.G.F X Y (λ _ → f (pt A)) k)

  extension : (k : typ S.G.F → Y) → unit-family k →∙ target-family k
  extension k = First.FirstComposition.extend S.F.F S.G.F Unit* X Y
    (λ _ → tt*) (λ _ → f (pt A)) k

  right-null : Path (typ S.G.F → Y)
    (λ y → g (fst y)) (λ _ → g (pt B))
  right-null i y = snd y i

  unit-back : unit-family (λ _ → g (pt B)) →∙ unit-family (λ y → g (fst y))
  unit-back = Split.inverse-map (cong unit-family right-null)

  before-extension : unit-family (λ y → g (fst y)) →∙ Square.On.total-fiber middle
  before-extension = extension (λ y → g (fst y))

  extension-natural : right-back ∘∙ S.ExtendFirst.extend
    ≡ before-extension ∘∙ unit-back
  extension-natural = sym (Transport.inverse-natural unit-family target-family extension right-null)

  right-stage : (S.F.F ⋀∙ S.G.F)
    →∙ unit-family (λ y → g (fst y))
  right-stage = unit-back ∘∙ (S.ExtendSecond.map ∘∙ S.U.into-total-fiber)

  -- Equality of the original full source maps, with every fourth
  -- fiber coordinate retained throughout parameterized transport.
  reordered-null-stage : S.null-stage ≡ left-back ∘∙ (before-extension ∘∙ right-stage)
  reordered-null-stage = null-stage-split
    ∙ cong (left-back ∘∙_)
      (sym (∘∙-assoc right-back S.ExtendFirst.extend
         (S.ExtendSecond.map ∘∙ S.U.into-total-fiber))
       ∙ cong (_∘∙ (S.ExtendSecond.map ∘∙ S.U.into-total-fiber)) extension-natural
       ∙ ∘∙-assoc before-extension unit-back (S.ExtendSecond.map ∘∙ S.U.into-total-fiber))
