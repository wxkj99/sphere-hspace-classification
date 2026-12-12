{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalBaseRemainder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; doubleℕ; inj-+m)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Hopf.AdemPresentation using (Op)
open import Hopf.Dimensions using (pow2)
open import Hopf.ActionLaws using (zeroH; act-zero)
open import Hopf.SquareStability using (sqClass)
open import Hopf.DetectorCartan using (even-row)
open import Hopf.CriticalSuspensionUnstable using (outside; suspend-killed)
import Hopf.CriticalEvaluationCore as Core
import Hopf.SuspendedDetectorPolynomial as Polynomial
import Hopf.CriticalPrimaryRows as Rows
import Hopf.CriticalBasePolynomial as Poly

private
  module P = Polynomial.FromRow even-row
  X = Core.SuspP 10
  x₁ : Core.H 12 X
  x₁ = Poly.input
  x₂ : Core.H 14 X
  x₂ = Core.σ 10 4 (Core.yPow 2)
  x₄ : Core.H 18 X
  x₄ = Poly.next-input

  after-zero : ∀ m r d (a : Op d) (x : Core.H m X)
    → sqClass m r x ≡ zeroH (m + r)
    → Core.act (m + r) d a (sqClass m r x) ≡ zeroH ((m + r) + d)
  after-zero m r d a x killed = cong (Core.act (m + r) d a) killed ∙ act-zero (m + r) d a

  small₄ : ∀ l → l ≤ 2 → sqClass 18 (pow2 l) x₄ ≡ zeroH (18 + pow2 l)
  small₄ l le = suspend-killed 10 8 (pow2 l) (7 , refl) (Core.yPow 4) (P.primary 2 l le)

  small₂ : ∀ l → l ≤ 1 → sqClass 14 (pow2 l) x₂ ≡ zeroH (14 + pow2 l)
  small₂ l le = suspend-killed 10 4 (pow2 l) (3 , refl) (Core.yPow 2) (P.primary 1 l le)

  small₁ : sqClass 12 1 x₁ ≡ zeroH 13
  small₁ = suspend-killed 10 2 1 (1 , refl) (Core.yPow 1) (P.primary 0 0 ≤-refl)

  high₂ : sqClass 14 8 x₂ ≡ zeroH 22
  high₂ = suspend-killed 10 4 8 (3 , refl) (Core.yPow 2)
    (outside 4 8 (λ le → <-irrefl (≤-trans (3 , refl) le)) (Core.yPow 2))

  high₁₄ : sqClass 12 4 x₁ ≡ zeroH 16
  high₁₄ = suspend-killed 10 2 4 (1 , refl) (Core.yPow 1)
    (outside 2 4 (λ le → <-irrefl (≤-trans (1 , refl) le)) (Core.yPow 1))

  high₁₈ : sqClass 12 8 x₁ ≡ zeroH 20
  high₁₈ = suspend-killed 10 2 8 (1 , refl) (Core.yPow 1)
    (outside 2 8 (λ le → <-irrefl (≤-trans (5 , refl) le)) (Core.yPow 1))

  module Last = Rows.At 18 2 4 x₄
  last : (a : Op 4) → Core.act 18 4 a x₄ ≡ zeroH 22
  last = Last.kill (3 , refl) (3 , refl)
    (λ l le d p a → after-zero 18 (pow2 l) d a x₄ (small₄ l le))

  module Middle = Rows.At 14 3 8 x₂
  middle-rows : Middle.Rows
  middle-rows zero le d p a = after-zero 14 1 d a x₂ (small₂ 0 zero-≤)
  middle-rows (suc zero) le d p a = after-zero 14 2 d a x₂ (small₂ 1 ≤-refl)
  middle-rows (suc (suc zero)) le d p a = cong (Core.act 18 d a) Poly.second-top
    ∙ subst (λ d → (a : Op d) → Core.act 18 d a x₄ ≡ zeroH (18 + d))
      (sym (inj-+m {m = 4} p)) last a
  middle-rows (suc (suc (suc zero))) le d p a = after-zero 14 8 d a x₂ high₂
  middle-rows (suc (suc (suc (suc l)))) le d p a = Empty.rec
    (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred le))))

  middle : (a : Op 8) → Core.act 14 8 a x₂ ≡ zeroH 22
  middle = Middle.kill (7 , refl) (7 , refl) middle-rows

  module First = Rows.At 12 3 10 x₁
  first-rows : First.Rows
  first-rows zero le d p a = after-zero 12 1 d a x₁ small₁
  first-rows (suc zero) le d p a = cong (Core.act 14 d a) Poly.first-top
    ∙ subst (λ d → (a : Op d) → Core.act 14 d a x₂ ≡ zeroH (14 + d))
      (sym (inj-+m {m = 2} p)) middle a
  first-rows (suc (suc zero)) le d p a = after-zero 12 4 d a x₁ high₁₄
  first-rows (suc (suc (suc zero))) le d p a = after-zero 12 8 d a x₁ high₁₈
  first-rows (suc (suc (suc (suc l)))) le d p a = Empty.rec
    (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred le))))

-- The only branches that can survive a rightmost dyadic square are
-- y → y² → y⁴. At that point the remaining degree is 4 < 8, so the
-- polynomial gap kills it. This proves the whole A₁₀ remainder at once.
opaque
  vanishes : (a : Op 10) → Core.act 12 10 a Poly.input ≡ zeroH 22
  vanishes = First.kill (9 , refl) (5 , refl) first-rows
