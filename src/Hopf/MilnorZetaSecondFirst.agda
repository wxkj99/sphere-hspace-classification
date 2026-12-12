{-# OPTIONS --safe #-}
module Hopf.MilnorZetaSecondFirst where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤Dec; ≤ᵇ→≤; <ᵇ→<; ¬≤ᵇ→>ᵇ)
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialZeta as Zeta
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialSecondGradientBase as Gradient
import Hopf.MilnorProfileWeightResidues as Residues
import Hopf.MilnorProfileGradientFactor as Factor
import Hopf.MilnorZetaProfileRawDerivative as Raw
import Hopf.MilnorZetaProfileVariables as Variables
import Hopf.MilnorZetaProfileTotal as Total
import Hopf.MilnorZetaProfileSums as Sums
open import Hopf.MilnorZetaProfileSumNatural using (sum-hom)

private
  not-below : (m n : ℕ) → ¬ (m ≤ n) → n < m
  not-below m n apart = <ᵇ→< (¬≤ᵇ→>ᵇ m n (λ low → apart (≤ᵇ→≤ low)))

-- The first coefficient on B_(k+1) has a canonical preimage in B_k.
-- This is the finite residue sum used by the independent quadratic
-- calculation, so its individual summands remain available there.
module At (N k : ℕ) where
  module P = Polynomial.At N
  module S = Scaling.At N
  module Q = Zeta.At N
  module D = Derivative.At N
  module G = Gradient.At N (suc k)
  module Sum = Sums.At P.ring
  open CommRingStr (snd P.ring)
  module H = IsCommRingHom (snd (S.profileHom k))
  open RingTheory (CommRing→Ring P.ring) using (0LeftAnnihilates)

  raw-first : P.P → P.P
  raw-first p = G.gradient (λ i → D.derivative i p)

  opaque
    raw-image : (p : P.P)
      → S.profile k (raw-first p) ≡ Q.toXi (Total.At.coefficient N (suc k) p)
    raw-image p = sym (Factor.At.raw N (suc k) p)

    image : (p : P.P)
      → Variables.At.profile N k (raw-first p) ≡ Total.At.coefficient N (suc k) p
    image p = sym (Factor.At.formula N (suc k) p)
