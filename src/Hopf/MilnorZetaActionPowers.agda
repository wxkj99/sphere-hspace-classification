{-# OPTIONS --safe #-}
module Hopf.MilnorZetaActionPowers where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; zero; suc; +-comm) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤-trans; ≤-sucℕ)
open import Cubical.Data.FinData.Base using () renaming (zero to fz; suc to fs)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorZetaPrefix as Prefix
import Hopf.MilnorFrobeniusRing as Frobenius
import Hopf.MilnorZetaActionPolynomial as Polynomial
import Hopf.MilnorZetaActionBounds as Bounds
open Bounds using (Slot; index; cost; pow2-plus)

module At (N : ℕ) where
  module Z = Polynomial.At N
  module P = Z.P
  module D = Z.D
  module R = CommRingStr (snd D.T.ring)
  module S = CommRingStr (snd P.ring)
  module EP = Exponentiation P.ring
  module ET = Exponentiation D.T.ring
  module F = Frobenius.At D.T.ring D.T.constants
  module Sum = Bounds.Sum D.T.ring
  open EP using () renaming (_^_ to _^P_)
  open ET using () renaming (_^_ to _^T_)

  η : ℕ → P.P
  η c = Z.Q.toZeta (Z.xi c)

  powered : ℕ → ℕ → P.P
  powered m c = η c ^P pow2 m

  private
    eta-zero : η 0 ≡ S.1r
    eta-zero = Z.zeta-variable 0 zero-≤

    parameter-power : ∀ m c → (D.parameter ^T pow2 c) ^T pow2 m
      ≡ D.parameter ^T pow2 (m +ℕ c)
    parameter-power m c = sym (ET.^-rdist-·ℕ D.parameter (pow2 c) (pow2 m))
      ∙ cong (D.parameter ^T_) (sym (pow2-plus c m) ∙ cong pow2 (+-comm c m))

  opaque
    total-zero : ∀ m → D.total (powered m 0) ≡ R.1r
    total-zero m = cong D.total (cong (_^P pow2 m) eta-zero ∙ EP.1ⁿ≡1 (pow2 m))
      ∙ IsCommRingHom.pres1 (snd D.totalHom)

    embedded-zero : ∀ m → Z.lift (powered m 0) ≡ R.1r
    embedded-zero m = cong Z.lift (cong (_^P pow2 m) eta-zero ∙ EP.1ⁿ≡1 (pow2 m))
      ∙ IsCommRingHom.pres1 (snd Z.L.hom)

    powered-generator : ∀ m c → suc c ≤ N → D.total (powered m (suc c))
      ≡ Z.lift (powered m (suc c))
        R.+ ((D.parameter ^T pow2 (m +ℕ c)) R.· ((D.total (η c)) ^T pow2 m))
    powered-generator m c small = Prefix.Natural.power D.totalHom (η (suc c)) (pow2 m)
      ∙ cong (_^T pow2 m) (Z.on-generator c small)
      ∙ F.dyadic m (Z.lift (η (suc c))) ((D.parameter ^T pow2 c) R.· D.total (η c))
      ∙ cong₂ R._+_ (sym (Prefix.Natural.power Z.L.hom (η (suc c)) (pow2 m)))
        (ET.^-ldist-· (D.parameter ^T pow2 c) (D.total (η c)) (pow2 m)
          ∙ cong (R._· ((D.total (η c)) ^T pow2 m)) (parameter-power m c))

    recurrence : ∀ m c → suc c ≤ N → D.total (powered m (suc c))
      ≡ Z.lift (powered m (suc c))
        R.+ ((D.parameter ^T pow2 (m +ℕ c)) R.· D.total (powered m c))
    recurrence m c small = powered-generator m c small
      ∙ cong (λ q → Z.lift (powered m (suc c)) R.+ ((D.parameter ^T pow2 (m +ℕ c)) R.· q))
        (sym (Prefix.Natural.power D.totalHom (η c) (pow2 m)))

  term : ∀ m c → Slot c → D.T.P
  term m c i = (D.parameter ^T cost m c i) R.· Z.lift (powered m (index c i))

  -- All indices of this finite expansion have been bounded independently
  -- in Bounds.cost-bound.  This exposes the actual finite polynomial, so
  -- extracting a coefficient needs no support or convergence hypothesis.
  opaque
    expansion : ∀ m c → c ≤ N → D.total (powered m c) ≡ Sum.sum c (term m c)
    expansion m zero small = total-zero m ∙ sym (embedded-zero m)
      ∙ sym (R.·IdL (Z.lift (powered m 0)))
    expansion m (suc c) small = recurrence m c small
      ∙ cong₂ R._+_ (sym (R.·IdL (Z.lift (powered m (suc c)))))
        (cong ((D.parameter ^T pow2 (m +ℕ c)) R.·_) (expansion m c (≤-trans ≤-sucℕ small))
          ∙ Sum.multiply c (D.parameter ^T pow2 (m +ℕ c)) (term m c)
          ∙ Sum.congruent c _ _ (λ i →
            R.·Assoc (D.parameter ^T pow2 (m +ℕ c)) (D.parameter ^T cost m c i)
              (Z.lift (powered m (index c i)))
            ∙ cong (R._· Z.lift (powered m (index c i)))
              (ET.·-of-^-is-^-of-+ D.parameter (pow2 (m +ℕ c)) (cost m c i))))
