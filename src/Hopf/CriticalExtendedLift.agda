module Hopf.CriticalExtendedLift where

open import Cubical.Foundations.Prelude hiding (Lift; lift)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Hopf.CycleModule using (NormalizedFamily)
open import Hopf.Dimensions using (pow2)
open import Hopf.FiniteLifts using (finite-choice)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.SquareStability using (sqClass)
import Hopf.PrimaryFiber as S
import Hopf.CriticalHeightMap as Height

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) (m : ℕ) (X : Type) where
  module M = Height.At j large Z m
  private
    h = pow2 j
    h₂ = pow2 (suc j)
    n = (m + h₂) + h

  u : S.H m (typ M.ExtendedFiber)
  u = ST.∣ fst ∣₂

  Vanishing : S.H m X → Type
  Vanishing v = ((l : ℕ) → l ≤ j → sqClass m (pow2 l) v ≡ zeroH (m + pow2 l))
    × (sqClass (m + h₂) h (sqClass m h₂ v) ≡ zeroH n)

  Lift : S.H m X → Type
  Lift v = Σ[ g ∈ (X → typ M.ExtendedFiber) ] (S.pull m g u ≡ v)

  -- The extra nullhomotopy concerns the actual composite Sq^h Sq^(2h).
  -- All finitely many nullhomotopies remain under one truncation.
  lift : (v : S.H m X) → Vanishing v → PT.∥ Lift v ∥₁
  lift = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → PT.squash₁)) on-reps
    where
    on-reps : (f : X → S.K m) → Vanishing ST.∣ f ∣₂ → PT.∥ Lift ST.∣ f ∣₂ ∥₁
    on-reps f (small , extra) = PT.rec PT.squash₁
      (λ nulls → PT.map (assemble nulls) (Iso.fun ST.PathIdTrunc₀Iso extra))
      (finite-choice j Null (λ l le → Iso.fun ST.PathIdTrunc₀Iso (small l le)))
      where
      Null : ℕ → Type
      Null l = (λ x → S.s (pow2 l) m .fst (f x)) ≡ (λ _ → 0ₖ (m + pow2 l))
      Extra : Type
      Extra = (λ x → S.s h (m + h₂) .fst (S.s h₂ m .fst (f x))) ≡ (λ _ → 0ₖ n)
      assemble : ((l : ℕ) → l ≤ j → Null l) → Extra → Lift ST.∣ f ∣₂
      assemble nulls extra = (λ x → f x , λ i → (λ l le → nulls l le i x) , extra i x) , refl
