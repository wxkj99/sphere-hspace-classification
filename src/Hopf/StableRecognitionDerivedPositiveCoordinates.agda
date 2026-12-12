{-# OPTIONS --safe #-}
module Hopf.StableRecognitionDerivedPositiveCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Hopf.StableRecognitionDerivedIndices using (source-stage)
import Hopf.StableRecognitionDerivedNativeRange as Range

-- An explicit predecessor from the supplied Nat inequality.  There is
-- no propositional choice and no new positivity assumption.
predecessor : (a : ℕ) → 3 ≤ a → ℕ
predecessor a large = fst large + 2

successor : (a : ℕ) (large : 3 ≤ a) → suc (predecessor a large) ≡ a
successor a large = sym (+-suc (fst large) 2) ∙ snd large

module Source (s a : ℕ) (large : 3 ≤ a) where
  bound : 3 ≤ source-stage s a
  bound = Range.source-large s a large

  index : ℕ
  index = predecessor (source-stage s a) bound

  coordinate : suc index ≡ source-stage s a
  coordinate = successor (source-stage s a) bound
