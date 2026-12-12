{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileInjection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.CommRing
import Hopf.MilnorZetaProfileVariables as Variables
import Hopf.MilnorPolynomialProfileSteps as Steps

module At (N : ℕ) where
  module V = Variables.At N
  module P = V.P
  module Q = V.Q
  module S = V.S
  open CommRingStr (snd P.ring) using (0r)

  opaque
    injective : ∀ j p q → V.profile j p ≡ V.profile j q → p ≡ q
    injective j p q same = Steps.At.injective N j p q
      (sym (Q.xi-zeta (S.profile j p)) ∙ cong Q.toXi same ∙ Q.xi-zeta (S.profile j q))

    zero-kernel : ∀ j p → V.profile j p ≡ 0r → p ≡ 0r
    zero-kernel j p vanishes = injective j p 0r (vanishes ∙ sym (IsCommRingHom.pres0 (snd (V.profileHom j))))
