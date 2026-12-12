{-# OPTIONS --cubical --safe #-}

module HSpaceHopfBridge where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (abs)
open import Hopf.Invariant using (AttachingMap; H)
open import Hopf.Main using (odd-Hopf-invariant)
open import HSpaceLocalSimplifications public

-- An absolute-value-one Hopf invariant is odd, so the main obstruction
-- theorem followed by the dimension reindexing gives the allowed dimensions.
abs-Hopf-invariant-to-dimension :
  (k : ℕ) (f : AttachingMap k) →
  abs (H k f) ≡ 1 → AllowedDimension (suc k)
abs-Hopf-invariant-to-dimension k f unit =
  allowed-to-dimension (odd-Hopf-invariant k f (abs-one-is-odd {z = H k f} unit))
