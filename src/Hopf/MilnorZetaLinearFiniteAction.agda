{-# OPTIONS --safe #-}
module Hopf.MilnorZetaLinearFiniteAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
import Hopf.MilnorZetaProfileSums as Sums
open import Hopf.MilnorZetaProfileSumNatural using (sum-linear)

-- Keep the finite linear calculation polymorphic in the ring and maps.
-- Actual profile, Taylor and right-action laws are supplied only at the
-- final application, so their implementations need not be normalized.
module At {ℓ} (R : CommRing ℓ) where
  A = fst R
  open CommRingStr (snd R)
  open RingTheory (CommRing→Ring R) using (0RightAnnihilates)
  module Sum = Sums.At R

  module Maps (old step action first low : A → A) where
    ProductLaw : Type ℓ
    ProductLaw = (p q : A) → action (old (p · q))
      ≡ ((old p · action (old q)) + (old q · action (old p))) + (low p · low q)

    opaque
      term : ProductLaw
        → (∀ p → action (old (step p)) ≡ first p)
        → (∀ p → low (step p) ≡ 0r)
        → (x : A) → action (old x) ≡ 0r
        → (p : A) → action (old (x · step p)) ≡ old x · first p
      term product step-action step-low x killed p = product x (step p)
        ∙ cong₂ _+_
          (cong₂ _+_ (cong (old x ·_) (step-action p))
            (cong (old (step p) ·_) killed ∙ 0RightAnnihilates (old (step p))))
          (cong (low x ·_) (step-low p) ∙ 0RightAnnihilates (low x))
        ∙ +IdR ((old x · first p) + 0r) ∙ +IdR (old x · first p)

      linear : (n : ℕ) (e f : Fin n → A) (gradient : A → A)
        → (∀ n (g : Fin n → A) → old (Sum.sum n g) ≡ Sum.sum n (λ i → old (g i)))
        → (∀ p q → old (p · q) ≡ old p · old q)
        → action 0r ≡ 0r
        → (∀ p q → action (p + q) ≡ action p + action q)
        → (∀ p → first p ≡ old (gradient p))
        → (∀ i p → action (old (e i · step p)) ≡ old (e i) · first p)
        → action (old (Sum.sum n (λ i → e i · step (f i))))
          ≡ old (Sum.sum n (λ i → e i · gradient (f i)))
      linear n e f gradient old-sum old-product action-zero action-add first-form term-form =
        cong action (old-sum n (λ i → e i · step (f i)))
        ∙ sum-linear R R action action-zero action-add n (λ i → old (e i · step (f i)))
        ∙ Sum.congruent n
          (λ i → action (old (e i · step (f i))))
          (λ i → old (e i · gradient (f i)))
          (λ i → term-form i (f i)
            ∙ cong (old (e i) ·_) (first-form (f i))
            ∙ sym (old-product (e i) (gradient (f i))))
        ∙ sym (old-sum n (λ i → e i · gradient (f i)))
