{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; suc; _+_; doubleℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.Algebra using (normalizedCycles)
open import Hopf.LoopingAction using (Gr; tag)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.SquareStability using (sqClass)
open import Hopf.CriticalSuspensionAction using (sigma-reflects-zero)
open import Hopf.DetectorPowers using (powers-nonzero)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalHeightInput as Input
import Hopf.CriticalHeightMap as Height
import Hopf.CriticalDetection as Detection

private
  IsZero : ∀ {X : Type} → Gr X → Type
  IsZero (n , a) = a ≡ zeroH n

module At (j : ℕ) (large : 2 ≤ j) where
  h = pow2 j
  h₂ = pow2 (suc j)
  -- N = 4h+2. This fixed choice lies in the cofiber comparison range;
  -- no existence of a suitable suspension height is left as an input.
  t = 2 + h₂
  m = t + doubleℕ h
  n = m + h₂
  next-large : 2 ≤ suc j
  next-large = ≤-suc large
  module M = Height.At j large normalizedCycles m
  module I = Input.At j large normalizedCycles
  module S = I.AtSuspension t
  module Next = Core.Critical (suc j) t next-large

  positive : 1 ≤ m
  positive = ≤-trans (1 , refl) ≤SumLeft
  stable : suc h₂ ≤ n
  stable = ≤-+-≤ positive ≤-refl

  chosen : Core.H (n + h₂) (Core.F (suc j) n)
  chosen = Core.φ 0 (suc j) n zero-≤ Next.gap stable

  standard : Core.H (n + h₂) (Core.F (suc j) n)
  standard = M.Standard.class positive

  output : Gr (Core.SuspP t)
  output = tag (t + doubleℕ (h₂ + h)) (Core.σ t (doubleℕ (h₂ + h)) (Core.yPow (h₂ + h)))

  -- This calculation is on the explicit extended fiber and standard
  -- cycle z†. Its lower-height input is C_j along the finite suspension
  -- chain, already supplied by CriticalDetection from an observation.
  Value : Type
  Value = ((s : ℕ) → Core.CriticalValue j s large)
    → (D : M.Diagram.Diagram) (g : Core.SuspP t → typ M.ExtendedFiber)
    → Core.pull m g S.Lift.u ≡ S.input
    → tag (n + h₂) (Core.pull (n + h₂) (λ x → fst (M.Chosen.T D) (g x)) standard) ≡ output

  -- A separate change-of-normalization calculation; it uses the old
  -- cycle difference in degree 2h+1 and low values at height j+1.
  Normalization : Type
  Normalization = (D : M.Diagram.Diagram) (g : Core.SuspP t → typ M.ExtendedFiber)
    → Core.pull m g S.Lift.u ≡ S.input
    → Core.pull (n + h₂) (λ x → fst (M.Chosen.T D) (g x)) chosen
      ≡ Core.pull (n + h₂) (λ x → fst (M.Chosen.T D) (g x)) standard

  private
    output-nonzero : ¬ IsZero output
    output-nonzero p = powers-nonzero (h₂ + h)
      (sigma-reflects-zero t (doubleℕ (h₂ + h)) positive-output (Core.yPow (h₂ + h)) p)
      where
      positive-output : 1 ≤ doubleℕ (h₂ + h)
      positive-output = subst (1 ≤_) (sym (double-as-sum (h₂ + h)))
        (≤-trans (≤-trans (pow2-positive (suc j)) ≤SumLeft) ≤SumLeft)

    -- Transport both the input and its lift together with their degree.
    -- This avoids assuming that arithmetic casts preserve a chosen map
    -- definitionally when n is identified with t+4h.
    WitnessOver : Gr (Core.SuspP t) → Type
    WitnessOver (d , v) = Σ[ g ∈ (Core.SuspP t → Core.F (suc j) d) ]
      ((Core.pull d g (Core.u (suc j) d) ≡ v)
       × ((st : suc h₂ ≤ d) → ¬ (Core.pull (d + h₂) g
          (Core.φ 0 (suc j) d zero-≤ Next.gap st) ≡ zeroH (d + h₂))))

  detect : Value → Normalization → ((s : ℕ) → Core.CriticalValue j s large)
    → Detection.At.Observation (suc j) next-large
  detect value normalize previous = PT.rec2 PT.squash₁
    (λ D g → PT.∣ t , finish D (fst g) (snd g) ∣₁) M.maps S.lifting
    where
    finish : (D : M.Diagram.Diagram) (g : Core.SuspP t → typ M.ExtendedFiber)
      → Core.pull m g S.Lift.u ≡ S.input → Detection.At.Witness (suc j) next-large t
    finish D g covers = lowered .fst , lowered .snd .fst , lowered .snd .snd Next.stable
      where
      tg : Core.SuspP t → Core.F (suc j) n
      tg x = fst (M.Chosen.T D) (g x)
      input-path : tag n (Core.pull n tg (Core.u (suc j) n))
        ≡ tag (t + doubleℕ h₂) (Core.σ t (doubleℕ h₂) (Core.yPow h₂))
      input-path = cong (tag n) (cong (sqClass m h₂) covers) ∙ I.suspended-top t
      nonzero : (st : suc h₂ ≤ n) → ¬ (Core.pull (n + h₂) tg
        (Core.φ 0 (suc j) n zero-≤ Next.gap st) ≡ zeroH (n + h₂))
      nonzero st killed = output-nonzero (subst IsZero (value previous D g covers)
        (sym (normalize D g covers) ∙ cong (λ p → Core.pull (n + h₂) tg
          (Core.φ 0 (suc j) n zero-≤ Next.gap p)) (isProp≤ stable st) ∙ killed))
      lowered : WitnessOver (tag (t + doubleℕ h₂) (Core.σ t (doubleℕ h₂) (Core.yPow h₂)))
      lowered = subst WitnessOver input-path (tg , refl , nonzero)
