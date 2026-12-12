{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFinitePageProducts where

-- The actual recursive native family supplies the finite fixed-offset
-- products.  There is no input asserting any missing multiplication.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionDerivedIndices using (offset; guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionDerivedPageProducts as Actual
import Hopf.StableRecognitionDerivedPhysicalPageProducts as Physical

module At (B : Type) (F : B → Type) (D s : ℕ) (pages : s ≤ guard D) where
  private
    module P = Pages.At B F D
    family = Actual.Sections.all-pages B F (offset D) (offset D) s
    module Result = Physical.Bounded B F D s pages family

  products : (p q r u : ℕ) → (p + r) + (q + u) ≤ guard D
    → Bilinear {R = Integral.ℤRing} (P.page s p q) (P.page s r u) (P.page s (p + r) (q + u))
  products = Result.products

  value : ∀ p q r u total x y → Bilinear.value (products p q r u total) x y
    ≡ Bilinear.value (Result.products p q r u total) x y
  value p q r u total x y = refl
