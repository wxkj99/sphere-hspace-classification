{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadShortPairingCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
import Hopf.StableRecognitionWhiteheadAdjacentCanonicalPairing as Adjacent

-- These equalities retain the original adjacent-arrow coordinates.
-- Its short path and length-one pairing do not depend on the long
-- length or on the later homotopy degrees.  The claims are checked at
-- the full pointed-map level before any homotopy group or truncation.
module At (B : Type) (F : B → Type) (M N w v : ℕ) where
  private module P (s n m : ℕ) = Adjacent.At B F M N w v s n m

  pairing-independent : (s n m : ℕ)
    → P.short-pairing s n m ≡ P.short-pairing 0 0 0
  pairing-independent s n m = refl

  bilinear-independent : (s t n m : ℕ)
    → P.short-bilinear s n m ≡ P.short-bilinear t n m
  bilinear-independent s t n m = refl
