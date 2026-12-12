{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Data.FinData.Base using (Fin; toℕ; weakenFin) renaming (zero to fz; suc to fs)
open import Cubical.Algebra.CommRing
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPolynomialSlice as Slice
import Hopf.MilnorZetaProfileVariables as Variables
import Hopf.MilnorZetaProfileTotal as Total
import Hopf.MilnorZetaProfileDerivative as Formula
import Hopf.MilnorZetaProfileSecondGenerators as Second
import Hopf.MilnorZetaProfileAnnihilation as Annihilation
import Hopf.MilnorZetaProfileMap as ProfileMap
import Hopf.MilnorZetaProfileSums as Sums
open import Hopf.MilnorZetaProfileSumNatural using (sum-hom)

-- Give the actual right-action formulas with one common transparent
-- action symbol.  Specializing the finite number of variables therefore
-- does not have to expand several equivalent total-action definitions.
module At (N : ℕ) where
  module P = Polynomial.At N
  module Sum = Sums.At P.ring
  open CommRingStr (snd P.ring)

  profile : ℕ → P.P → P.P
  profile = Variables.At.profile N
  action : ℕ → P.P → P.P
  action = Slice.At.action N
  coefficient : ℕ → P.P → P.P
  coefficient j p = action (pow2 j) (profile j p)
  weight : ℕ → Fin N → P.P
  weight j i = coefficient j (Variables.At.var N i)

  opaque
    hom-value : (j : ℕ) (p : P.P) → fst (ProfileMap.At.hom N j) p ≡ profile j p
    hom-value = ProfileMap.At.value N

    next : (j : ℕ) (p : P.P) → profile j (Scaling.At.step N (suc j) p) ≡ profile (suc j) p
    next = Annihilation.At.next N

    lower-powers : (j i : ℕ) → i < j → (p : P.P) → action (pow2 i) (profile j p) ≡ 0r
    lower-powers = Annihilation.At.lower-powers N

    profile-unit : (j : ℕ) → profile j 1r ≡ 1r
    profile-unit j = IsCommRingHom.pres1 (snd (Variables.At.profileHom N j))

    profile-product : (j : ℕ) (p q : P.P) → profile j (p · q) ≡ profile j p · profile j q
    profile-product j = IsCommRingHom.pres· (snd (Variables.At.profileHom N j))

    profile-sum : (j n : ℕ) (f : Fin n → P.P)
      → profile j (Sum.sum n f) ≡ Sum.sum n (λ i → profile j (f i))
    profile-sum j = sum-hom (Variables.At.profileHom N j)

    unit : (j : ℕ) → action (pow2 j) 1r ≡ 0r
    unit j = cong (action (pow2 j)) (sym (IsCommRingHom.pres1 (snd (Variables.At.profileHom N j))))
      ∙ Total.At.coefficient-one N j

    formula : (j : ℕ) (p : P.P) → coefficient j p
      ≡ Sum.sum N (λ i → weight j i · profile j (Derivative.At.derivative N i p))
    formula = Formula.At.formula N

    inactive : (j : ℕ) (i : Fin N) → j < toℕ i → weight j i ≡ 0r
    inactive = Total.At.weight-inactive N

    second-low : (j : ℕ) (i : Fin N) → toℕ i ≤ j
      → action (pow2 (suc j)) (profile j (Variables.At.var N i)) ≡ 0r
    second-low = Second.At.on-low N

    second-product : (j : ℕ) (p q : P.P)
      → action (pow2 (suc j)) (profile j (p · q))
        ≡ ((profile j p · action (pow2 (suc j)) (profile j q))
          + (profile j q · action (pow2 (suc j)) (profile j p)))
          + (coefficient j p · coefficient j q)
    second-product = Total.At.second-product N

module Nonempty (N k : ℕ) where
  module A = At (suc N)
  open CommRingStr (snd A.P.ring)
  opaque
    first-zero : A.weight (suc k) fz ≡ 1r
    first-zero = Second.Nonempty.first-zero N k

    first-next : (i : Fin N) → toℕ (fs i) ≤ suc k
      → A.weight (suc k) (fs i) ≡ A.profile k (Variables.At.var (suc N) (weakenFin i))
    first-next = Second.Nonempty.first-next N k
