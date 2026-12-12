{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileRawDerivative where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; zero-≤)
open import Cubical.Data.FinData.Base using (Fin; toℕ; weakenFin) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (weakenRespToℕ)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorZetaPrefix as Prefix
import Hopf.MilnorZetaProfileSums as Sums
open import Hopf.MilnorZetaProfileSumNatural public using (sum-linear; sum-hom)
import Hopf.MilnorZetaProfileDerivative as Derivative
open import Hopf.MilnorZetaProfileVariables using (height)
import Hopf.MilnorZetaProfileVariables as Variables
open import Hopf.MilnorPolynomialProfiles using (atom; atom-zero; atom-finite)

module At (N j : ℕ) where
  module M = Derivative.At N j
  module F = M.F
  module P = M.P
  module Q = F.V.Q
  module S = F.V.S
  module Sum = Sums.At P.ring
  open CommRingStr (snd P.ring)
  open Exponentiation P.ring
  module H = IsCommRingHom (snd Q.xiHom)

  weight : Fin N → P.P
  weight i = Q.toXi (F.weight i)

  profile : P.P → P.P
  profile = S.profile j

  gradient : P.P → P.P
  gradient p = Sum.sum N (λ i → weight i · profile (M.D.derivative i p))

  opaque
    image-profile : ∀ p → Q.toXi (F.profile p) ≡ profile p
    image-profile p = Q.xi-zeta (profile p)

    formula : ∀ p → Q.toXi (F.coefficient p) ≡ gradient p
    formula p = cong Q.toXi (M.formula p)
      ∙ sum-hom Q.xiHom N (λ i → F.weight i · F.profile (M.D.derivative i p))
      ∙ Sum.congruent N _ _ (λ i → H.pres· (F.weight i) (F.profile (M.D.derivative i p))
        ∙ cong (weight i ·_) (image-profile (M.D.derivative i p)))

    weight-active : ∀ i → toℕ i ≤ j
      → weight i ≡ F.A.Z.xi (toℕ i) ^ pow2 (height j i)
    weight-active i active = cong Q.toXi (F.weight-active i active)
      ∙ Prefix.Natural.power Q.xiHom (F.A.η (toℕ i)) (pow2 (height j i))
      ∙ cong (_^ pow2 (height j i)) (Q.xi-zeta (F.A.Z.xi (toℕ i)))

    weight-inactive : ∀ i → j < toℕ i → weight i ≡ 0r
    weight-inactive i inactive = cong Q.toXi (F.weight-inactive i inactive) ∙ H.pres0

    kernel : ∀ p → F.coefficient p ≡ 0r → gradient p ≡ 0r
    kernel p vanishes = sym (formula p) ∙ cong Q.toXi vanishes ∙ H.pres0

height-weaken : ∀ {N} j (i : Fin N) → height j (weakenFin i) ≡ height j i
height-weaken j fz = refl
height-weaken j (fs i) = height-weaken (predℕ j) i

module Nonempty (N j : ℕ) where
  module A = At (suc N) j
  module B = At (suc N) (suc j)
  module V = Variables.At (suc N)
  open CommRingStr (snd A.P.ring)
  open Exponentiation A.P.ring

  opaque
    weight-first : A.weight fz ≡ 1r
    weight-first = A.weight-active fz zero-≤
      ∙ cong (_^ pow2 j) (cong A.P.monomial (atom-zero (suc N))) ∙ 1ⁿ≡1 (pow2 j)

    weight-next : (i : Fin N) → toℕ (fs i) ≤ suc j
      → B.weight (fs i) ≡ V.S.profile j (V.var (weakenFin i))
    weight-next i active = B.weight-active (fs i) active
      ∙ cong (_^ pow2 (height j i)) (cong A.P.monomial
        (cong (λ k → atom (suc N) (suc k)) (sym (weakenRespToℕ i)) ∙ atom-finite (fs (weakenFin i))))
      ∙ cong (λ k → V.var (weakenFin i) ^ pow2 k) (sym (height-weaken j i))
      ∙ sym (V.scaled-variable j (weakenFin i))
