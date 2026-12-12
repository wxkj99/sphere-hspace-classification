{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightRemainder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; doubleℕ; inj-+m)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Hopf.AdemPresentation using (Op)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.ActionLaws using (zeroH; act-zero)
open import Hopf.SquareStability using (sqClass)
open import Hopf.DetectorCartan using (even-row)
open import Hopf.CriticalSuspensionUnstable using (outside; suspend-killed)
open import Hopf.CriticalSuspensionAction using (square)
open import Hopf.LoopingAction using (Gr)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalHeightDetection as Height
import Hopf.SuspendedDetectorPolynomial as Polynomial
import Hopf.CriticalPrimaryRows as Rows

private
  module Poly = Polynomial.FromRow even-row
  three-ranges : ∀ j l → l ≤ suc (suc j)
    → (l ≤ j) ⊎ ((l ≡ suc j) ⊎ (l ≡ suc (suc j)))
  three-ranges j l bound with ≤-split bound
  ... | inr path = inr (inr path)
  ... | inl below with ≤-split (pred-≤-pred below)
  ... | inr path = inr (inl path)
  ... | inl small = inl (pred-≤-pred small)

  IsZero : ∀ {X : Type} → Gr X → Type
  IsZero (d , x) = x ≡ zeroH d

  after-zero : ∀ {X : Type} m r d (a : Op d) (x : Core.H m X)
    → sqClass m r x ≡ zeroH (m + r)
    → Core.act (m + r) d a (sqClass m r x) ≡ zeroH ((m + r) + d)
  after-zero m r d a x killed = cong (Core.act (m + r) d a) killed ∙ act-zero (m + r) d a

module At (j : ℕ) (large : 2 ≤ j) where
  module H = Height.At j large
  open H using (h; h₂; m; t)
  q = pow2 (suc (suc j))
  X = Core.SuspP t
  input : Core.H m X
  input = H.S.input
  next : Core.H (m + h₂) X
  next = sqClass m h₂ input

  private
    positive : ∀ k → 1 ≤ doubleℕ (pow2 k)
    positive k = subst (1 ≤_) (sym (double-as-sum (pow2 k)))
      (≤-trans (pow2-positive k) ≤SumLeft)

  opaque
    next-small : ∀ l → l ≤ suc j
      → sqClass (m + h₂) (pow2 l) next ≡ zeroH ((m + h₂) + pow2 l)
    next-small l bound = subst (λ x → IsZero (square (pow2 l) x))
      (sym (H.I.suspended-top t))
      (suspend-killed t (doubleℕ h₂) (pow2 l) (positive (suc j)) (Core.yPow h₂)
        (Poly.primary (suc j) l bound))

  private
    module Last = Rows.At (m + h₂) (suc j) h₂ next

  opaque
    last : (a : Op h₂) → Core.act (m + h₂) h₂ a next ≡ zeroH ((m + h₂) + h₂)
    last = Last.kill (pow2-positive (suc j))
      (≤-+-≤ (pow2-positive (suc j)) ≤-refl)
      (λ l bound d path a → after-zero (m + h₂) (pow2 l) d a next (next-small l bound))

  opaque
    high-square : sqClass m q input ≡ zeroH (m + q)
    high-square = suspend-killed t (doubleℕ h) q (positive j) (Core.yPow h)
      (outside (doubleℕ h) q
        (λ bound → <-irrefl (≤-trans (subst (_< q) (sym (double-as-sum h))
          (≤-+-≤ (pow2-positive (suc j)) ≤-refl)) bound)) (Core.yPow h))

  private
    module First = Rows.At m (suc (suc j)) q input
    Row : ℕ → Type
    Row l = (d : ℕ) → d + pow2 l ≡ q → (a : Op d)
      → Core.act (m + pow2 l) d a (sqClass m (pow2 l) input) ≡ zeroH ((m + pow2 l) + d)

    middle-row : Row (suc j)
    middle-row d path a = subst
      (λ d → (a : Op d) → Core.act (m + h₂) d a next ≡ zeroH ((m + h₂) + d))
      (sym (inj-+m {m = h₂} path)) last a

    high-row : Row (suc (suc j))
    high-row d path a = after-zero m q d a input high-square

    first-rows : First.Rows
    first-rows l bound = choose (three-ranges j l bound)
      where
      choose : (l ≤ j) ⊎ ((l ≡ suc j) ⊎ (l ≡ suc (suc j))) → Row l
      choose (inl small) d path a = after-zero m (pow2 l) d a input (H.S.small l small)
      choose (inr (inl same)) = subst Row (sym same) middle-row
      choose (inr (inr same)) = subst Row (sym same) high-row

  -- All A_(4h) terms vanish on the suspended y^h. The only surviving
  -- first dyadic square is the top square, whose remaining A_(2h)
  -- action vanishes by the next polynomial gap.
  opaque
    vanishes : (a : Op q) → Core.act m q a input ≡ zeroH (m + q)
    vanishes = First.kill (pow2-positive (suc (suc j)))
      (≤-+-≤ (pow2-positive (suc (suc j))) ≤-refl) first-rows
