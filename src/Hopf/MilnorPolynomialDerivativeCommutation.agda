{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialDerivativeCommutation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.FinData.Base using (Fin)
import Cubical.Data.Vec.Base as V
import Hopf.PolynomialGradient as Squarefree
import Hopf.PolynomialGradientParity as Gradient
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialDerivative as Derivative

private
  module G = Gradient.Ordinary Bool false
  module S = Squarefree.Coeff Bool false

  twice-block : ∀ {N} (i j : Fin N) (p : V.Vec ℕ N → Bool) e s
    → G.δ i (G.δ j p) (Gradient.join e s)
      ≡ S.∂ i (S.∂ j (G.block p e)) s
  twice-block i j p e s = G.δ-block i (G.δ j p) e s
    ∙ cong (λ q → S.∂ i q s) (funExt (G.δ-block j p e))

  commute-coefficients : ∀ {N} (i j : Fin N) (p : V.Vec ℕ N → Bool) v
    → G.δ i (G.δ j p) v ≡ G.δ j (G.δ i p) v
  commute-coefficients i j p v = subst
    (λ u → G.δ i (G.δ j p) u ≡ G.δ j (G.δ i p) u) (Gradient.join-split v)
    (twice-block i j p (V.map Gradient.half v) (V.map Gradient.bit v)
      ∙ S.gradient-closed (G.block p (V.map Gradient.half v)) i j (V.map Gradient.bit v)
      ∙ sym (twice-block j i p (V.map Gradient.half v) (V.map Gradient.bit v)))

  square-coefficients : ∀ {N} (i : Fin N) (p : V.Vec ℕ N → Bool) v
    → G.δ i (G.δ i p) v ≡ false
  square-coefficients i p v = subst
    (λ u → G.δ i (G.δ i p) u ≡ false) (Gradient.join-split v)
    (twice-block i i p (V.map Gradient.half v) (V.map Gradient.bit v)
      ∙ S.gradient-diagonal (G.block p (V.map Gradient.half v)) i (V.map Gradient.bit v))

module At (N : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N
  module D = Derivative.At N

  private
    twice-coefficient : ∀ i j p v
      → C.coefficient (D.derivative i (D.derivative j p)) v
        ≡ G.δ i (G.δ j (C.coefficient p)) v
    twice-coefficient i j p v = D.coefficient-derivative i (D.derivative j p) v
      ∙ cong (λ q → G.δ i q v) (funExt (D.coefficient-derivative j p))

  opaque
    commute : ∀ i j p
      → D.derivative i (D.derivative j p) ≡ D.derivative j (D.derivative i p)
    commute i j p = C.separates _ _ λ v → twice-coefficient i j p v
      ∙ commute-coefficients i j (C.coefficient p) v ∙ sym (twice-coefficient j i p v)

    square-zero : ∀ i p → D.derivative i (D.derivative i p) ≡ z
    square-zero i p = C.zero-kernel _ λ v → twice-coefficient i i p v
      ∙ square-coefficients i (C.coefficient p) v
