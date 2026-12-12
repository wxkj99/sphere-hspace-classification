{-# OPTIONS --safe #-}
module Hopf.StableRecognitionDerivedPairingIndices where

-- Exact coordinates of the actual long-relative smash product.  The
-- extra target loop adds one homotopy degree.  These identities are
-- used to transport actual modules, not to equate dimensions silently.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionDerivedIndices
open import Hopf.StableRecognitionMappingCoefficients using (height; height-sum)

private
  stage-polynomial : (a b t : ℕ)
    → (a + t) + (b + t) ≡ (a + b + t) + t
  stage-polynomial a b t = solveℕ!

  degree-polynomial : (k l s : ℕ)
    → suc (suc (suc (k + s)) + (l + s)) ≡ (k + l + s + 3) + s
  degree-polynomial k l s = solveℕ!

product-stage : (s a b : ℕ)
  → source-stage s a + source-stage s b
    ≡ source-stage s (a + b + triangle s)
product-stage s a b = cong₂ _+_ (source-stage-formula s a) (source-stage-formula s b)
  ∙ stage-polynomial a b (triangle s)
  ∙ sym (source-stage-formula s (a + b + triangle s))

product-degree : (s k l : ℕ)
  → suc (height (suc (suc (homotopy-index s k))) (homotopy-index s l))
    ≡ homotopy-index s (k + l + s + 3)
product-degree s k l = cong suc
    (height-sum (suc (suc (homotopy-index s k))) (homotopy-index s l))
  ∙ cong₂ (λ x y → suc (suc (suc x) + y))
      (homotopy-index-formula s k) (homotopy-index-formula s l)
  ∙ degree-polynomial k l s
  ∙ sym (homotopy-index-formula s (k + l + s + 3))

module Window (s a b k l : ℕ) where
  h c m : ℕ
  h = suc s
  c = h + a + b + triangle s
  m = k + l + s + 4

  private
    cc-stage′ : (t : ℕ) → (h + a) + (h + b) + t ≡ h + (h + a + b + t)
    cc-stage′ t = solveℕ!
    uc-stage′ : (t : ℕ) → a + (h + b) + t ≡ h + a + b + t
    uc-stage′ t = solveℕ!
    cu-stage′ : (t : ℕ) → (h + a) + b + t ≡ h + a + b + t
    cu-stage′ t = solveℕ!
    lc-stage′ : (t : ℕ) → (h + (h + a)) + (h + b) + t ≡ h + (h + (h + a + b + t))
    lc-stage′ t = solveℕ!
    cl-stage′ : (t : ℕ) → (h + a) + (h + (h + b)) + t ≡ h + (h + (h + a + b + t))
    cl-stage′ t = solveℕ!
    ul-stage′ : (t : ℕ) → a + (h + (h + b)) + t ≡ h + (h + a + b + t)
    ul-stage′ t = solveℕ!
    lu-stage′ : (t : ℕ) → (h + (h + a)) + b + t ≡ h + (h + a + b + t)
    lu-stage′ t = solveℕ!

  cc-stage : (h + a) + (h + b) + triangle s ≡ h + c
  cc-stage = cc-stage′ (triangle s)
  uc-stage : a + (h + b) + triangle s ≡ c
  uc-stage = uc-stage′ (triangle s)
  cu-stage : (h + a) + b + triangle s ≡ c
  cu-stage = cu-stage′ (triangle s)
  lc-stage : (h + (h + a)) + (h + b) + triangle s ≡ h + (h + c)
  lc-stage = lc-stage′ (triangle s)
  cl-stage : (h + a) + (h + (h + b)) + triangle s ≡ h + (h + c)
  cl-stage = cl-stage′ (triangle s)
  ul-stage : a + (h + (h + b)) + triangle s ≡ h + c
  ul-stage = ul-stage′ (triangle s)
  lu-stage : (h + (h + a)) + b + triangle s ≡ h + c
  lu-stage = lu-stage′ (triangle s)

  cc-degree : suc k + suc l + s + 3 ≡ suc m
  cc-degree = solveℕ!
  uc-degree : suc (suc k) + suc l + s + 3 ≡ suc (suc m)
  uc-degree = solveℕ!
  cu-degree : suc k + suc (suc l) + s + 3 ≡ suc (suc m)
  cu-degree = solveℕ!
  lc-degree : k + suc l + s + 3 ≡ m
  lc-degree = solveℕ!
  cl-degree : suc k + l + s + 3 ≡ m
  cl-degree = solveℕ!
  ul-degree : suc (suc k) + l + s + 3 ≡ suc m
  ul-degree = solveℕ!
  lu-degree : k + suc (suc l) + s + 3 ≡ suc m
  lu-degree = solveℕ!

  private
    next-stage′ : (t : ℕ) → a + b + (h + t) ≡ h + a + b + t
    next-stage′ t = solveℕ!

  next-stage : a + b + triangle (suc s) ≡ c
  next-stage = next-stage′ (triangle s)

  next-degree : k + l + suc s + 3 ≡ m
  next-degree = solveℕ!
