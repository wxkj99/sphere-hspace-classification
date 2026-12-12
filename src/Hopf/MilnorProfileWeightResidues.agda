{-# OPTIONS --safe #-}
module Hopf.MilnorProfileWeightResidues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ)
open import Cubical.Data.Nat.Order using (_≤_; ¬-<-zero)
open import Cubical.Data.FinData.Base using (Fin; toℕ; weakenFin) renaming (zero to fz; suc to fs)
open import Cubical.Algebra.CommRing
import Cubical.Data.Empty as Empty
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialProfileSteps as Steps
import Hopf.MilnorPolynomialParityBlock as Blocks
import Hopf.MilnorPolynomialResidueProduct as Product
import Hopf.MilnorZetaProfileRawDerivative as Raw
open import Hopf.MilnorPrefixParity using (offset)
open import Hopf.MilnorPrefixMasks using (zero-offset)
open import Hopf.MilnorPrefixMaskSingles using (offset-single)
open import Hopf.MilnorProfileResidues using (label; predecessor-bound)

opaque
  weight-image : ∀ {N} j (i : Fin N) (active : toℕ i ≤ j)
    → Raw.At.weight N j i ≡ Scaling.At.profile N (predℕ j)
      (Polynomial.At.monomial N (offset j (label j i active)))
  weight-image {suc N} j fz active = Raw.Nonempty.weight-first N j ∙ sym
    (cong (λ v → S.profile (predℕ j) (P.monomial v)) (zero-offset j (suc N))
      ∙ IsCommRingHom.pres1 (snd (S.profileHom (predℕ j))))
    where
    module P = Polynomial.At (suc N)
    module S = Scaling.At (suc N)
  weight-image zero (fs i) active = Empty.rec (¬-<-zero active)
  weight-image {suc N} (suc j) (fs i) active = Raw.Nonempty.weight-next N j i active
    ∙ cong (λ v → Scaling.At.profile (suc N) j (Polynomial.At.monomial (suc N) v))
      (sym (offset-single (suc j) (weakenFin i) (predecessor-bound (suc j) i active)))

module At (N j : ℕ) where
  open Polynomial.At N
  module R = Raw.At N j
  module S = Scaling.At N
  module B = Blocks.At N
  module P = Product.At N
  module H = IsCommRingHom (snd (S.profileHom (predℕ j)))

  opaque
    weighted-term : (i : Fin N) (active : toℕ i ≤ j) (p : Polynomial.At.P N)
      → R.weight i ⊗ S.profile j p
        ≡ S.profile (predℕ j) (B.include j (label j i active) p)
    weighted-term i active p = cong₂ _⊗_ (weight-image j i active) (sym (Steps.At.previous N j p))
      ∙ sym (H.pres· (monomial (offset j (label j i active))) (S.step j p))
      ∙ cong (S.profile (predℕ j)) (sym (P.include-product j (label j i active) p))
