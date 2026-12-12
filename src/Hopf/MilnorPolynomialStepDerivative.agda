{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialStepDerivative where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_<_; ¬-<-zero; pred-≤-pred)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool using (false)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.PolynomialGradientParity as Gradient
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPolynomialDerivativeMonomial as Monomial
import Hopf.MilnorPolynomialProfileScaling as Scaling
open import Hopf.MilnorFiniteProfiles using (unitVec)

private
  bit-double : ∀ n → Gradient.bit (n + n) ≡ false
  bit-double zero = refl
  bit-double (suc n) = cong Gradient.bit (cong suc (+-suc n n)) ∙ bit-double n

  even-coordinate : ∀ {N} m (i : Fin N) → toℕ i < m → ∀ v
    → Gradient.bit (V.lookup i (Scaling.twiceFirst m v)) ≡ false
  even-coordinate zero i small v = Empty.rec (¬-<-zero small)
  even-coordinate (suc m) fz small (x V.∷ v) = bit-double x
  even-coordinate (suc m) (fs i) small (x V.∷ v) = even-coordinate m i (pred-≤-pred small) v

  twice-unit : ∀ {N} m (i : Fin N) → toℕ i < m
    → Scaling.twiceFirst m (unitVec i) ≡ unitVec i +n-vec unitVec i
  twice-unit zero i small = Empty.rec (¬-<-zero small)
  twice-unit {suc N} (suc m) fz small = cong (2 V.∷_)
    (Scaling.twice-zero N m ∙ sym (+n-vec-lid (V.replicate 0)))
  twice-unit (suc m) (fs i) small = cong (0 V.∷_) (twice-unit m i (pred-≤-pred small))

module At (N : ℕ) where
  open Polynomial.At N
  module D = Derivative.At N
  module M = Monomial.At N
  module S = Scaling.At N

  opaque
    on-step : ∀ m (i : Fin N) → toℕ i < m → ∀ p → D.derivative i (S.step m p) ≡ z
    on-step m i small p = PT.rec (setP _ _) finish (span p)
      where
      on-monomial : ∀ u → D.derivative i (S.step m (monomial u)) ≡ z
      on-monomial u = M.on-monomial i (Scaling.twiceFirst m u)
        ∙ cong (λ b → M.scale b (monomial (Monomial.lower i (Scaling.twiceFirst m u))))
          (even-coordinate m i small u)
      on-list : ∀ xs → D.derivative i (S.step m (sumPoly xs)) ≡ z
      on-list [] = D.zero i
      on-list (u ∷ us) = D.add i (S.step m (monomial u)) (S.step m (sumPoly us))
        ∙ cong₂ _⊞_ (on-monomial u) (on-list us) ∙ unit-add z
      finish : (Σ[ xs ∈ List Mon ] (sumPoly xs ≡ p)) → D.derivative i (S.step m p) ≡ z
      finish (xs , same) = cong (λ q → D.derivative i (S.step m q)) (sym same) ∙ on-list xs

    variable-square : ∀ m (i : Fin N) → toℕ i < m
      → S.step m (monomial (unitVec i)) ≡ monomial (unitVec i) ⊗ monomial (unitVec i)
    variable-square m i small = cong monomial (twice-unit m i small)
