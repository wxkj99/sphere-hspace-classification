{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileSecondGenerators where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; injSuc; +-suc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Nat.Order using
  (_≤_; _<_; ≤-refl; zero-≤; ≤-sucℕ; ≤-trans; pred-≤-pred; ≤0→≡0; ≤-+-≤; <≤-trans; ≤SumRight)
open import Cubical.Data.FinData.Base using (Fin; toℕ; weakenFin) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (toℕ<n; weakenRespToℕ)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
import Hopf.MilnorZetaProfileVariables as Variables
open Variables using (height; height-active)
import Hopf.MilnorZetaProfileTotal as Total

private
  height-zero : ∀ {N} j (i : Fin N) → j ≤ toℕ i → height j i ≡ 0
  height-zero j fz small = ≤0→≡0 small
  height-zero zero (fs i) small = height-zero zero i zero-≤
  height-zero (suc j) (fs i) small = height-zero j i (pred-≤-pred small)

  height-weaken : ∀ {N} j (i : Fin N) → height j (weakenFin i) ≡ height j i
  height-weaken j fz = refl
  height-weaken j (fs i) = height-weaken (predℕ j) i

  pow2-strict : ∀ {m n} → m < n → pow2 m < pow2 n
  pow2-strict {m} small = <≤-trans (≤-+-≤ (pow2-positive m) ≤-refl) (pow2-mono small)

module At (N j : ℕ) where
  module F = Total.At N j
  module V = F.V
  module A = F.A
  module P = F.P
  module R = CommRingStr (snd P.ring)

  second : P.P → P.P
  second p = A.T.slice (pow2 (suc j)) (A.D.total (F.profile p))

  powered-zero : ∀ c → A.powered 0 c ≡ A.η c
  powered-zero c = R.·IdR (A.η c)

  opaque
    on-low : ∀ i → toℕ i ≤ j → second (V.var i) ≡ R.0r
    on-low i small = cong (λ p → A.T.slice (pow2 (suc j)) (A.D.total p)) (V.generator j i)
      ∙ cong (λ r → A.T.slice r (A.D.total (A.powered (height j i) (suc (toℕ i)))))
        (sym (cong pow2 (+-suc (height j i) (toℕ i) ∙ cong suc (height-active j i small))))
      ∙ A.double-zero (height j i) (toℕ i) (toℕ<n i)

    on-high : ∀ i → suc j < toℕ i → second (V.var i) ≡ R.0r
    on-high i high = cong (λ p → A.T.slice (pow2 (suc j)) (A.D.total p)) (V.generator j i)
      ∙ A.below (pow2 (suc j)) (height j i) (toℕ i) (toℕ<n i) (pow2-positive (suc j))
        (pow2-strict {m = suc j} {n = height j i +ℕ toℕ i}
          (<≤-trans high (≤SumRight {n = toℕ i} {k = height j i})))

    on-critical : ∀ i → toℕ i ≡ suc j → second (V.var i) ≡ A.η (suc j)
    on-critical i same = cong (λ p → A.T.slice (pow2 (suc j)) (A.D.total p)) (V.generator j i)
      ∙ cong (λ r → A.T.slice r (A.D.total (A.powered (height j i) (suc (toℕ i)))))
        (sym (cong pow2 (cong (_+ℕ toℕ i) height-path ∙ same)))
      ∙ A.leading (height j i) (toℕ i) (toℕ<n i)
      ∙ cong₂ A.powered height-path same ∙ powered-zero (suc j)
      where
      height-path : height j i ≡ 0
      height-path = height-zero j i (subst (j ≤_) (sym same) ≤-sucℕ)

-- For the second-order kernel argument, the previous profile is the
-- coefficient ring.  These formulas put both families of coefficients
-- directly in that actual image.
module Nonempty (N k : ℕ) where
  module F = Total.At (suc N) (suc k)
  module V = F.V
  module A = F.A
  module S = At (suc N) (suc k)
  open CommRingStr (snd F.P.ring)
  open Exponentiation F.P.ring

  opaque
    first-zero : F.weight fz ≡ 1r
    first-zero = F.weight-active fz zero-≤
      ∙ cong (_^ pow2 (suc k)) (A.Z.zeta-variable 0 zero-≤) ∙ 1ⁿ≡1 (pow2 (suc k))

    first-next : (i : Fin N) → toℕ (fs i) ≤ suc k
      → F.weight (fs i) ≡ V.profile k (V.var (weakenFin i))
    first-next i active = F.weight-active (fs i) active
      ∙ cong₂ A.powered (sym (height-weaken k i)) (sym (cong suc (weakenRespToℕ i)))
      ∙ sym (V.generator k (weakenFin i))

    second-next : (i : Fin N) → toℕ (fs i) ≡ suc (suc k)
      → S.second (V.var (fs i)) ≡ V.profile k (V.var (weakenFin i))
    second-next i critical = S.on-critical (fs i) critical ∙ sym right
      where
      degree : toℕ (weakenFin i) ≡ suc k
      degree = weakenRespToℕ i ∙ injSuc critical
      height-path : height k (weakenFin i) ≡ 0
      height-path = height-zero k (weakenFin i) (subst (k ≤_) (sym degree) ≤-sucℕ)
      right : V.profile k (V.var (weakenFin i)) ≡ A.η (suc (suc k))
      right = V.generator k (weakenFin i) ∙ cong₂ A.powered height-path (cong suc degree)
        ∙ S.powered-zero (suc (suc k))
