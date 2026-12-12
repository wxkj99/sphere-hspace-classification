{-# OPTIONS --safe #-}
module Hopf.MilnorZetaLinearFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
import Hopf.MilnorPolynomialLinearCoordinates as Coordinates
import Hopf.MilnorFinitePrefixSum as Prefix
open import Hopf.MilnorZetaProfileSumNatural using (sum-hom)

-- Keep the finite summation argument abstract in its coefficient
-- homomorphism. Actual ζ maps instantiate this already-checked proof.
module At (m r : ℕ) where
  open Coordinates.At m r
  module R = CommRingStr (snd ring)
  module RT = RingTheory (CommRing→Ring ring)
  module PrefixSum = Prefix.At ring

  module With (old : CommRingHom ring ring)
    (new : P → P) (weight : Fin N → P) (coeff : P → P)
    (next : ∀ p → new p ≡ fst old (S.step m p))
    (active : ∀ i → weight (index i) ≡ fst old (e i))
    (inactive : ∀ i → weight (Prefix.right (suc m) {r = r} i) ≡ z)
    (formula : ∀ p → coeff p ≡ Sum.sum N (λ i → weight i ⊗ new (D.derivative i p))) where
    module H = IsCommRingHom (snd old)

    opaque
      first : ∀ p → coeff p ≡ fst old (linear (λ i → D.derivative (index i) p))
      first p = formula p
        ∙ PrefixSum.prefix (suc m) r terms
          (λ i → cong (_⊗ new (D.derivative (Prefix.right (suc m) i) p)) (inactive i)
            ∙ RT.0LeftAnnihilates (new (D.derivative (Prefix.right (suc m) i) p)))
        ∙ Sum.congruent (suc m) (λ i → terms (index i)) images
          (λ i → cong₂ _⊗_ (active i) (next (D.derivative (index i) p))
            ∙ sym (H.pres· (e i) (S.step m (D.derivative (index i) p))))
        ∙ sym (sum-hom old (suc m) (λ i → e i ⊗ S.step m (D.derivative (index i) p)))
        where
        terms : Fin N → P
        terms i = weight i ⊗ new (D.derivative i p)
        images : Fin (suc m) → P
        images i = fst old (e i ⊗ S.step m (D.derivative (index i) p))
