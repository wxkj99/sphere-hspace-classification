{-# OPTIONS --lossy-unification #-}
module Hopf.DetectorProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; doubleℕ)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; cupH)
open import Hopf.CartanCoefficientGrades using (module Gr)
open import Hopf.GradedFamily using (map-path)
import Hopf.CriticalEvaluationCore as S

module G = Gr S.P

double-add : (t u : ℕ) → doubleℕ t + doubleℕ u ≡ doubleℕ (t + u)
double-add zero u = refl
double-add (suc t) u = cong (2 +_) (double-add t u)

product-degree : (t u : ℕ) → doubleℕ t +' doubleℕ u ≡ doubleℕ (t + u)
product-degree t u = +'≡+ (doubleℕ t) (doubleℕ u) ∙ double-add t u

private
  power : ℕ → G.G
  power t = G.tag (doubleℕ t) (S.yPow t)
  generator : G.G
  generator = G.tag 2 S.y

  opaque
    step : ∀ t → power (suc t) ≡ generator G.• power t
    step t = sym (G.cast (+'≡+ 2 (doubleℕ t))
      (cupH 2 (doubleℕ t) S.y (S.yPow t)))

    graded-product : (t u : ℕ) → power (t + u) ≡ power t G.• power u
    graded-product zero u = sym (map-path (G.tag (doubleℕ u))
      (Cup.1ₕ-⌣ {G'' = ℤ/2Ring} (doubleℕ u) (S.yPow u)))
    graded-product (suc t) u = step (t + u)
      ∙ map-path (generator G.•_) (graded-product t u)
      ∙ sym (G.assoc generator (power t) (power u))
      ∙ map-path (G._• power u) (sym (step t))

-- The product used by the geometric lift covers the original yPow
-- definition, with its specified degree transport.
opaque
  cup-powers : (t u : ℕ) →
    subst (λ n → H n S.P) (product-degree t u)
      (cupH (doubleℕ t) (doubleℕ u) (S.yPow t) (S.yPow u))
    ≡ S.yPow (t + u)
  cup-powers t u = G.read-grade (product-degree t u) (sym (graded-product t u))
