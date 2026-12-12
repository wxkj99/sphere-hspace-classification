{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadSectionConnectProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
import Hopf.StableRecognitionWhiteheadSectionOneFiber as Section
import Hopf.StableRecognitionSmashConnectProduct as Product

-- Both instances consume the actual original section pairing and its
-- already constructed whole-map basic connecting-input diagrams.
-- Their boundary formulas therefore have no remaining geometric input.
module At (B : Type) (F : B → Type) (M N w v u n m : ℕ) where
  module S = Section.At B F M N w v u

  module First = Product.First (Πᵘ∙ B S.X.upper) S.LeftBase S.Y.layer S.Target
    S.X.section-transition S.original S.left-low S.original-first-basic n m

  module Second = Product.Second S.X.layer (Πᵘ∙ B S.Y.upper) S.RightBase S.Target
    S.Y.section-transition S.original S.right-low S.original-second-basic n m
