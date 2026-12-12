{-# OPTIONS --cubical --safe --guardedness #-}
module HSpaceNecessity where

-- The supplied H-space itself determines the attaching map.  Its unit
-- Hopf invariant is proved by HSpaceHopfInvariant, then the ORIGINAL
-- Hopf invariant-one obstruction applies without additional hypotheses.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sum using (inl)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
open import HSpaceMereClassification
  using (HSpaceExists; AllowedDimension; allowed-dimension-is-prop)
open import HSpaceHopfInvariant using (hspace-Hopf-map)
open import HSpaceHopfBridge using (abs-Hopf-invariant-to-dimension)

actual-necessity : (n : ℕ) → HSpace (S₊∙ n) → AllowedDimension n
actual-necessity zero h = inl refl
actual-necessity (suc k) h =
  abs-Hopf-invariant-to-dimension k (fst (hspace-Hopf-map k h))
    (snd (hspace-Hopf-map k h))

necessity : (n : ℕ) → HSpaceExists n → AllowedDimension n
necessity n = PT.rec (allowed-dimension-is-prop n) (actual-necessity n)
