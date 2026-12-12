{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialProfileKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; predℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤Dec; ≤ᵇ→≤; <ᵇ→<; ¬≤ᵇ→>ᵇ; pred-≤-pred)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialParityBlock as Blocks
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialProfileSteps as Steps
import Hopf.MilnorPolynomialEvenKernel as Even
import Hopf.MilnorPolynomialResidueSum as Sum
import Hopf.MilnorProfileWeightResidues as Weights
import Hopf.MilnorZetaProfileRawDerivative as Raw
open import Hopf.MilnorPrefixParity using (join)
open import Hopf.MilnorProfileResidues using (label; label-injective)

private
  not-below : ∀ m n → ¬ (m ≤ n) → n < m
  not-below m n apart = <ᵇ→< (¬≤ᵇ→>ᵇ m n (λ low → apart (≤ᵇ→≤ low)))

module At (N j : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N
  module B = Blocks.At N
  module R = Raw.At N j
  module E = Even.At N
  module W = Weights.At N j
  module F = Sum.At N
  module S = Scaling.At N
  module H = Steps.At N
  module RT = RingTheory (CommRing→Ring ring)

  weighted : (Fin N → P) → P
  weighted f = R.Sum.sum N (λ i → R.weight i ⊗ S.profile j (f i))

  opaque
    read : ∀ f (i : Fin N) (active : toℕ i ≤ j) v
      → C.coefficient (weighted f) (Scaling.code (predℕ j) (join j v (label j i active)))
        ≡ C.coefficient (f i) v
    read f i active v = F.coefficient-sum N terms target
      ∙ Sum.sum-only N (λ k → C.coefficient (terms k) target) i (C.coefficient (f i) v)
        hit miss
      where
      terms : Fin N → P
      terms k = R.weight k ⊗ S.profile j (f k)
      target : Mon
      target = Scaling.code (predℕ j) (join j v (label j i active))
      hit : C.coefficient (terms i) target ≡ C.coefficient (f i) v
      hit = cong (λ p → C.coefficient p target) (W.weighted-term i active (f i))
        ∙ H.read (predℕ j) (B.include j (label j i active) (f i)) (join j v (label j i active))
        ∙ B.coefficient-include j (label j i active) (f i) v
      miss : (k : Fin N) → ¬ (k ≡ i) → C.coefficient (terms k) target ≡ false
      miss k apart = choose (≤Dec (toℕ k) j)
        where
        choose : Dec (toℕ k ≤ j) → C.coefficient (terms k) target ≡ false
        choose (yes small) = cong (λ p → C.coefficient p target) (W.weighted-term k small (f k))
          ∙ H.read (predℕ j) (B.include j (label j k small) (f k)) (join j v (label j i active))
          ∙ B.coefficient-other j (label j k small) (label j i active)
            (λ same → apart (label-injective j k i small active same)) (f k) v
        choose (no high) = cong (λ p → C.coefficient (p ⊗ S.profile j (f k)) target)
          (R.weight-inactive k (not-below (toℕ k) j high))
          ∙ cong (λ p → C.coefficient p target) (RT.0LeftAnnihilates (S.profile j (f k)))

    weighted-kernel : ∀ f → weighted f ≡ z → (i : Fin N) → toℕ i ≤ j → f i ≡ z
    weighted-kernel f vanishes i active = C.zero-kernel (f i) λ v → sym (read f i active v)
      ∙ cong (λ p → C.coefficient p (Scaling.code (predℕ j) (join j v (label j i active)))) vanishes

    prefix-kernel : ∀ p → R.F.coefficient p ≡ z → E.PrefixKernel (suc j) p
    prefix-kernel p vanishes i active = weighted-kernel (λ k → R.M.D.derivative k p)
      (R.kernel p vanishes) i (pred-≤-pred active)

    next : ∀ p → R.F.coefficient p ≡ z
      → Σ[ q ∈ P ] (S.profile j p ≡ S.profile (suc j) q)
    next p vanishes = E.next-profile j p (prefix-kernel p vanishes)
