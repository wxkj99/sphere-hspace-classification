{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionNonzeroRows where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (_∷_)
open import Hopf.StableRecognitionCoefficientSearch using (NonzeroRows)
open import Hopf.StableRecognitionMonomialDetection using (scalar; one-nonzero)
open import Hopf.StableRecognitionPolynomialColumns using (test; test-zero; sum-value)
open import Hopf.MilnorAdmissibleTargets using (padded; padded-length; length-targets)
import Hopf.MilnorTriangularPairing as Triangle

-- The original finite testing space is used unchanged. A least
-- admissible word in any distinct finite support contributes its unit
-- diagonal coefficient, while every other supported word contributes
-- zero. The actual Künneth test reads precisely that Boolean sum.
nonzero-rows : (m r : ℕ) → r ≤ m → NonzeroRows m r
nonzero-rows m r stable x xs distinct vanishes = one-nonzero
  (sym (cong scalar (detected .snd))
    ∙ sym (sum-value m r cs size (x ∷ xs))
    ∙ cong (test m r cs) vanishes ∙ test-zero m r cs)
  where
  detected = Triangle.Padded.detect-list m r x xs distinct
  w = detected .fst .fst
  cs = padded m w
  size = padded-length m w (≤-trans (length-targets w)
    (subst (_≤ m) (sym (detected .fst .snd .snd)) stable))
