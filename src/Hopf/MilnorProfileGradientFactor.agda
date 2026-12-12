{-# OPTIONS --safe #-}
module Hopf.MilnorProfileGradientFactor where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; predℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤Dec; ≤ᵇ→≤; <ᵇ→<; ¬≤ᵇ→>ᵇ)
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorZetaProfileRawDerivative as Raw
import Hopf.MilnorProfileWeightResidues as Weights
import Hopf.MilnorPolynomialSecondGradientBase as Gradient
open import Hopf.MilnorZetaProfileSumNatural using (sum-hom)

private
  not-below : ∀ m n → ¬ (m ≤ n) → n < m
  not-below m n apart = <ᵇ→< (¬≤ᵇ→>ᵇ m n (λ low → apart (≤ᵇ→≤ low)))

module At (N m : ℕ) where
  open Polynomial.At N
  module R = Raw.At N m
  module W = Weights.At N m
  module G = Gradient.At N m
  module S = R.S
  module Q = R.Q
  module H = IsCommRingHom (snd (S.profileHom (predℕ m)))
  module RT = RingTheory (CommRing→Ring ring)

  opaque
    term : ∀ i p → R.weight i ⊗ S.profile m p ≡ S.profile (predℕ m) (G.component i p)
    term i p = choose (≤Dec (toℕ i) m)
      where
      choose : Dec (toℕ i ≤ m) → R.weight i ⊗ S.profile m p ≡ S.profile (predℕ m) (G.component i p)
      choose (yes small) = W.weighted-term i small p
        ∙ cong (S.profile (predℕ m)) (sym (G.active i small p))
      choose (no high) = cong (_⊗ S.profile m p) (R.weight-inactive i (not-below (toℕ i) m high))
        ∙ RT.0LeftAnnihilates (S.profile m p) ∙ sym H.pres0
        ∙ cong (S.profile (predℕ m)) (sym (G.inactive i high p))

    raw : ∀ p → Q.toXi (R.F.coefficient p)
      ≡ S.profile (predℕ m) (G.gradient (λ i → R.M.D.derivative i p))
    raw p = R.formula p ∙ G.Sum.congruent N _ _ (λ i → term i (R.M.D.derivative i p))
      ∙ sym (sum-hom (S.profileHom (predℕ m)) N (λ i → G.component i (R.M.D.derivative i p)))

    formula : ∀ p → R.F.coefficient p
      ≡ R.F.V.profile (predℕ m) (G.gradient (λ i → R.M.D.derivative i p))
    formula p = sym (Q.zeta-xi (R.F.coefficient p)) ∙ cong Q.toZeta (raw p)
