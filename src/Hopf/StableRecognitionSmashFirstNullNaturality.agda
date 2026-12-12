{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFirstNullNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Path using (Square→compPath)
import Hopf.StableRecognitionPointedFiberSquare as FiberSquare
import Hopf.StableRecognitionRelativeSmashSource as Source
import Hopf.StableRecognitionSmashFiberGeneratorNaturality as Generator

-- Apply one full generator equality to the entire nullhomotopy.
-- The resulting square includes the second path coordinate of the
-- fiber.  No pointwise merely inhabited filler is selected.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module S = Source.At A B X Y f g
  module Before = Generator.At S.F.F S.G.F X Y
    (λ x → f (fst x)) (λ y → g (fst y))
  module After = Generator.At S.F.F S.G.F X Y
    (λ _ → f (pt A)) (λ y → g (fst y))

  variation : (x : typ S.F.F) (y : typ S.G.F)
    → Before.target (f (fst x)) y (snd y)
      ≡ Before.target (f (pt A)) y (snd y)
  variation x y = cong (λ v → Before.target v y (snd y)) (snd x)

  null-value : (x : typ S.F.F) (y : typ S.G.F)
    → fst (FiberSquare.On.row-map Before.S.square) (Before.source x y (snd y))
      ≡ fst (FiberSquare.On.row-map After.S.square) (After.source x y (snd y))
  null-value x y i = fst (FiberSquare.On.row-map
    (Generator.At.S.square S.F.F S.G.F X Y (λ x → snd x i) (λ y → g (fst y))))
    (Before.source x y (snd y))

  square : (x : typ S.F.F) (y : typ S.G.F)
    → Square (Before.value x y (snd y)) (After.value x y (snd y))
        (null-value x y) (variation x y)
  square x y i j = Generator.At.value S.F.F S.G.F X Y
    (λ x → snd x i) (λ y → g (fst y)) x y (snd y) j

  value : (x : typ S.F.F) (y : typ S.G.F)
    → null-value x y ∙ After.value x y (snd y)
      ≡ Before.value x y (snd y) ∙ variation x y
  value x y = Square→compPath (square x y)
