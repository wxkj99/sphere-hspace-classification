{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialPrefixIntegration where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Bool using (Bool; false; true)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.PolynomialGradientParity as Gradient
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPolynomialPrefixPotential as Prefix
import Hopf.MilnorFinitePrefixSum as Finite

index : ∀ {m r} → Fin m → Fin (m + r)
index = Finite.left

private module Ordinary = Gradient.Ordinary Bool false

partial-prefix : ∀ {m r} (i : Fin m) (f : V.Vec ℕ (m + r) → Bool)
  (u : V.Vec ℕ m) (v : V.Vec ℕ r)
  → Ordinary.δ (index i) f (u V.++ v)
    ≡ Gradient.Ordinary.δ (V.Vec ℕ r → Bool) (λ _ → false) i
        (λ x y → f (x V.++ y)) u v
partial-prefix fz f (x V.∷ u) v with Gradient.bit x
... | false = refl
... | true = refl
partial-prefix (fs i) f (x V.∷ u) v = partial-prefix i (λ w → f (x V.∷ w)) u v

module At (m r : ℕ) where
  open Polynomial.At (m + r) using (P; Mon)
  module C = Coefficients.At (m + r)
  module D = Derivative.At (m + r)
  module A = Prefix.At m r

  solve : (f : Fin m → P)
    → (∀ i j u v → A.G.δ i (A.components f j) u v ≡ A.G.δ j (A.components f i) u v)
    → (∀ i u v → A.G.δ i (A.components f i) u v ≡ false)
    → PT.∥ Σ[ p ∈ P ] ((i : Fin m) → D.derivative (index i) p ≡ f i) ∥₁
  solve f closed diagonal = PT.map finish (A.solve f closed diagonal)
    where
    finish : (Σ[ p ∈ P ] ((i : Fin m) (u : A.Prefix) (v : A.Tail)
        → A.G.δ i (A.coefficients p) u v ≡ A.coefficients (f i) u v))
      → Σ[ p ∈ P ] ((i : Fin m) → D.derivative (index i) p ≡ f i)
    finish (p , values) = p , λ i → D.equation (index i) p (f i) λ v →
      subst (λ w → Ordinary.δ (index i) (C.coefficient p) w ≡ C.coefficient (f i) w)
        (Prefix.join-split {m} v)
        (partial-prefix i (C.coefficient p) (fst (Prefix.split {m} v)) (snd (Prefix.split {m} v))
          ∙ values i (fst (Prefix.split {m} v)) (snd (Prefix.split {m} v)))
