{-# OPTIONS --safe #-}
module Hopf.CriticalHeightPolynomialLinear where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.AdemPresentation
open import Hopf.Dimensions using (pow2)
open import Hopf.CycleModule using (L; boundary; boundaryCell; boundaryTerm)
open import Hopf.BarSplitting using (boundary-onto)

-- Compare two actual linear evaluations after the constructive dyadic
-- rightmost-factor expansion. The target is arbitrary: cohomology and
-- finite Boolean coefficient modules use exactly the same elimination.
module Compare (j q : ℕ) (V : Type) (setV : isSet V)
  (z : V) (plus : V → V → V) (f g : Op q → V)
  (f-zero : f zeroOp ≡ z) (g-zero : g zeroOp ≡ z)
  (f-add : ∀ a b → f (a +A b) ≡ plus (f a) (f b))
  (g-add : ∀ a b → g (a +A b) ≡ plus (g a) (g b)) where

  Rows : Type
  Rows = (l : ℕ) → l ≤ j → (d : ℕ) → (p : d + pow2 l ≡ q)
    → (a : Op d)
    → f (subst Op p (a *A Sq (pow2 l)))
      ≡ g (subst Op p (a *A Sq (pow2 l)))

  private
    fold : (k : ℕ) (v : (l : ℕ) → l ≤ k → Op q)
      → (∀ l le → f (v l le) ≡ g (v l le))
      → f (fold≤ k _+A_ v) ≡ g (fold≤ k _+A_ v)
    fold zero v same = same 0 ≤-refl
    fold (suc k) v same = f-add _ _
      ∙ cong₂ plus (fold k (λ l le → v l (≤-suc le)) (λ l le → same l (≤-suc le)))
        (same (suc k) ≤-refl) ∙ sym (g-add _ _)

    boundary-same : Rows → (v : L j q) → f (boundary v) ≡ g (boundary v)
    boundary-same rows v = fold j (boundaryCell v)
      (λ l le → cell l le (≤Dec (pow2 l) q))
      where
      cell : (l : ℕ) (le : l ≤ j) (dec : Dec (pow2 l ≤ q))
        → f (boundaryTerm v l le dec) ≡ g (boundaryTerm v l le dec)
      cell l le (no _) = f-zero ∙ sym g-zero
      cell l le (yes (d , p)) = rows l le d p (v l le d p)

  all : 0 < q → q < pow2 (suc j) → Rows → (a : Op q) → f a ≡ g a
  all positive short rows a = PT.rec (setV _ _)
    (λ { (v , p) → cong f (sym p) ∙ boundary-same rows v ∙ cong g p })
    (boundary-onto j q positive short a)
