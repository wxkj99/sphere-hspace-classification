{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialClosedIntegration where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.FinData.Base using (Fin; weakenFin) renaming (zero to fz; suc to fs)
open import Cubical.Data.Bool using (false)
import Cubical.Data.Vec.Base as V
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
import Hopf.MilnorPolynomialLinearCoordinates as Linear
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialDerivativeCommutation as Commutation
import Hopf.MilnorPolynomialDerivativeProduct as Product
import Hopf.MilnorZetaProfileDerivativeVariables as Variables
import Hopf.MilnorZetaProfileSums as Sums
import Hopf.MilnorFinitePrefixSum as Prefix
import Hopf.MilnorPolynomialPrefixPotential as PrefixPotential
import Hopf.MilnorPolynomialPrefixIntegration as Integration
open Sums using (equal)

private
  equal-left : ∀ {m r} (i k : Fin m)
    → equal (Prefix.left {r = r} i) (Prefix.left {r = r} k) ≡ equal i k
  equal-left fz fz = refl
  equal-left fz (fs k) = refl
  equal-left (fs i) fz = refl
  equal-left (fs i) (fs k) = equal-left i k

  equal-weaken : ∀ {m} (i k : Fin m) → equal (weakenFin i) (weakenFin k) ≡ equal i k
  equal-weaken fz fz = refl
  equal-weaken fz (fs k) = refl
  equal-weaken (fs i) fz = refl
  equal-weaken (fs i) (fs k) = equal-weaken i k

  equal-sym : ∀ {m} (i k : Fin m) → equal i k ≡ equal k i
  equal-sym fz fz = refl
  equal-sym fz (fs k) = refl
  equal-sym (fs i) fz = refl
  equal-sym (fs i) (fs k) = equal-sym i k

-- The tail variables remain arbitrary parameters. A closed family and
-- its single residual trace equation give an actual finite polynomial
-- primitive; no formal-series realization is assumed.
module At (m r : ℕ) where
  open Linear.At m r
  module C = Coefficients.At N
  module Comm = Commutation.At N
  module DP = Product.At N
  module Var = Variables.At N
  module R = CommRingStr (snd ring)
  module RT = RingTheory (CommRing→Ring ring)
  module Potential = PrefixPotential.At (suc m) r
  module Integrate = Integration.At (suc m) r

  Closed : (Fin (suc m) → P) → Type
  Closed f = ∀ i k → D.derivative (index i) (f k) ≡ D.derivative (index k) (f i)

  private
    beta : (Fin (suc m) → P) → Fin (suc m) → P
    beta f i = D.derivative (index i) (f i)

    fixed : ∀ f → Closed f → ∀ i k → D.derivative (index i) (beta f k) ≡ z
    fixed f closed i k = Comm.commute (index i) (index k) (f k)
      ∙ cong (D.derivative (index k)) (closed i k) ∙ Comm.square-zero (index k) (f i)

    derivative-sum : ∀ i n (f : Fin n → P)
      → D.derivative i (Sum.sum n f) ≡ Sum.sum n (λ k → D.derivative i (f k))
    derivative-sum i zero f = D.zero i
    derivative-sum i (suc n) f = D.add i (f fz) (Sum.sum n (λ k → f (fs k)))
      ∙ cong (D.derivative i (f fz) ⊞_) (derivative-sum i n (λ k → f (fs k)))

    derivative-variable : ∀ i k
      → D.derivative (yindex i) (var (yindex k)) ≡ Sum.pick (equal k i) one
    derivative-variable i k = Var.on-variable (yindex i) (yindex k)
      ∙ cong (λ b → Sum.pick b one)
        (equal-left (weakenFin i) (weakenFin k) ∙ equal-weaken i k ∙ equal-sym i k)

    derivative-term : ∀ f → Closed f → ∀ i k
      → D.derivative (yindex i) (var (yindex k) ⊗ beta f (fs k))
        ≡ beta f (fs k) ⊗ Sum.pick (equal k i) one
    derivative-term f closed i k = DP.Rule.leibniz (yindex i) (var (yindex k)) (beta f (fs k))
      ∙ cong₂ _⊞_
        (cong (_⊗ beta f (fs k)) (derivative-variable i k))
        (cong (var (yindex k) ⊗_) (fixed f closed (weakenFin i) (fs k))
          ∙ RT.0RightAnnihilates (var (yindex k)))
      ∙ add-unit _ ∙ R.·Comm (Sum.pick (equal k i) one) (beta f (fs k))

    read-trace : ∀ f → Closed f → ∀ i
      → D.derivative (yindex i) (trace (jacobian f)) ≡ beta f (fs i)
    read-trace f closed i = D.add (yindex i) (beta f fz)
        (Sum.sum m (λ k → var (yindex k) ⊗ beta f (fs k)))
      ∙ cong₂ _⊞_ (fixed f closed (weakenFin i) fz)
        (derivative-sum (yindex i) m (λ k → var (yindex k) ⊗ beta f (fs k))
          ∙ Sum.congruent m _ _ (derivative-term f closed i)
          ∙ Sum.delta (λ k → beta f (fs k)) i)
      ∙ unit-add _

  opaque
    root-variable : ∀ i k
      → D.derivative (yindex i) (var (yindex k)) ≡ Sum.pick (equal k i) one
    root-variable = derivative-variable

    sum-derivative : ∀ i n (f : Fin n → P)
      → D.derivative i (Sum.sum n f) ≡ Sum.sum n (λ k → D.derivative i (f k))
    sum-derivative = derivative-sum

    diagonal : ∀ f → Closed f → trace (jacobian f) ≡ z
      → ∀ i → D.derivative (index i) (f i) ≡ z
    diagonal f closed gone = finish
      where
      later : ∀ i → beta f (fs i) ≡ z
      later i = sym (read-trace f closed i)
        ∙ cong (D.derivative (yindex i)) gone ∙ D.zero (yindex i)
      finish : ∀ i → beta f i ≡ z
      finish fz = sym (add-unit (beta f fz))
        ∙ cong (beta f fz ⊞_) (sym (Sum.all-zero m
          (λ k → var (yindex k) ⊗ beta f (fs k))
          (λ k → cong (var (yindex k) ⊗_) (later k) ∙ RT.0RightAnnihilates (var (yindex k)))))
        ∙ gone
      finish (fs i) = later i

  private
    derivative-prefix : ∀ i p u v
      → C.coefficient (D.derivative (index i) p) (u V.++ v)
        ≡ Potential.G.δ i (Potential.coefficients p) u v
    derivative-prefix i p u v = D.coefficient-derivative (index i) p (u V.++ v)
      ∙ Integration.partial-prefix i (C.coefficient p) u v

  opaque
    solve : (f : Fin (suc m) → P) → Closed f → trace (jacobian f) ≡ z
      → PT.∥ Σ[ b ∈ P ] ((i : Fin (suc m)) → D.derivative (index i) b ≡ f i) ∥₁
    solve f closed gone = Integrate.solve f
      (λ i k u v → sym (derivative-prefix i (f k) u v)
        ∙ cong (λ p → C.coefficient p (u V.++ v)) (closed i k)
        ∙ derivative-prefix k (f i) u v)
      (λ i u v → sym (derivative-prefix i (f i) u v)
        ∙ cong (λ p → C.coefficient p (u V.++ v)) (diagonal f closed gone i))
