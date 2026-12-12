{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadActualFirstConnect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Hopf.StableRecognitionWhiteheadLongRelativePairing as Original
import Hopf.StableRecognitionWhiteheadOneFiberLow as Low
import Hopf.StableRecognitionWhiteheadFirstConnect as Connect
import Hopf.StableRecognitionBorelSmashGeneratorComposition as Composition

-- Both generator-composition faces are now supplied by their actual
-- theorems.  No source-comparison, naturality-face, or normalization
-- parameter remains in this Whitehead instance.
module At (A : Type) (M N a v u : ℕ) where
  private
    b = suc v
    t = suc u
    module O = Original.At A M N a b t
    module C = O.C
    module S = O.S
    module L = Low.At A M N a v u
    module P = Connect.At A M N a v u
    module R = Composition.At S.F.F S.G.F (typ L.Upper) (typ L.Lower)
      (typ (C.P.Right.space∙ b)) fst (fst C.i) (λ y → fst C.j (fst y))
    module E = Composition.At S.F.F S.G.F Unit* (typ L.Lower)
      (typ (C.P.Right.space∙ b)) (λ _ → tt*) (λ _ → fst C.i (pt L.Upper))
      (λ y → fst C.j (fst y))

  restrict-faces : P.RestrictFaces
  restrict-faces x y = R.value x y (snd y)

  extend-faces : P.ExtendFaces
  extend-faces x y = E.value x y (snd y)

  private module Finished = P.WithFaces restrict-faces extend-faces
  open Finished using (basic-value; simple-value; connect-input; comparison) public
