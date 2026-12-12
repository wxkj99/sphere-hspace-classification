{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialDerivative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (≤-trans; ≤-sucℕ)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; if_then_else_; isSetBool)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.PolynomialGradientParity as Gradient
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialBox as Box
open Box using (Small)

bump : ∀ {N} → Fin N → V.Vec ℕ N → V.Vec ℕ N
bump fz (x V.∷ xs) = suc x V.∷ xs
bump (fs i) (x V.∷ xs) = x V.∷ bump i xs

private
  unbump-small : ∀ {N b} (i : Fin N) (v : V.Vec ℕ N) → Small b (bump i v) → Small b v
  unbump-small fz (x V.∷ xs) (low , rest) = ≤-trans ≤-sucℕ low , rest
  unbump-small (fs i) (x V.∷ xs) (low , rest) = low , unbump-small i xs rest

  module G = Gradient.Ordinary Bool false

  formula : ∀ {N} (i : Fin N) f (v : V.Vec ℕ N)
    → G.δ i f v ≡ (if Gradient.bit (V.lookup i v) then false else f (bump i v))
  formula fz f (x V.∷ xs) = refl
  formula (fs i) f (x V.∷ xs) = formula i (λ v → f (x V.∷ v)) xs

  δ-zero : ∀ {N} (i : Fin N) (v : V.Vec ℕ N) → G.δ i (λ _ → false) v ≡ false
  δ-zero fz (x V.∷ xs) with Gradient.bit x
  ... | false = refl
  ... | true = refl
  δ-zero (fs i) (x V.∷ xs) = δ-zero i xs

  δ-add : ∀ {N} (i : Fin N) f g (v : V.Vec ℕ N)
    → G.δ i (λ u → f u ⊕ g u) v ≡ G.δ i f v ⊕ G.δ i g v
  δ-add fz f g (x V.∷ xs) with Gradient.bit x
  ... | false = refl
  ... | true = refl
  δ-add (fs i) f g (x V.∷ xs) = δ-add i (λ v → f (x V.∷ v)) (λ v → g (x V.∷ v)) xs

module At (N : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N
  module B = Box.At N

  private
    bounded : ∀ b i f → B.Outside b f → B.Outside b (G.δ i f)
    bounded b i f finite v outside = formula i f v ∙ choose (Gradient.bit (V.lookup i v)) refl
      where
      choose : ∀ bit → Gradient.bit (V.lookup i v) ≡ bit
        → (if Gradient.bit (V.lookup i v) then false else f (bump i v)) ≡ false
      choose true eq = cong (λ bit → if bit then false else f (bump i v)) eq
      choose false eq = cong (λ bit → if bit then false else f (bump i v)) eq
        ∙ finite (bump i v) (λ small → outside (unbump-small i v small))

    Realizes : (Mon → Bool) → Type
    Realizes f = Σ[ p ∈ P ] ((v : Mon) → C.coefficient p v ≡ f v)

    unique : ∀ f → isProp (Realizes f)
    unique f (p , hp) (q , hq) = Σ≡Prop (λ r → isPropΠ λ v → isSetBool _ _)
      (C.separates p q (λ v → hp v ∙ sym (hq v)))

    witness : (i : Fin N) (p : P) → Realizes (G.δ i (C.coefficient p))
    witness i p = PT.rec (unique (G.δ i (C.coefficient p)))
      (λ { (b , finite) → B.realize-bounded b (G.δ i (C.coefficient p))
        (bounded b i (C.coefficient p) finite) }) (B.finite p)

  -- Existence comes from an explicitly enumerated support box;
  -- uniqueness comes from the actual DS coefficient separation. The
  -- resulting polynomial is independent of the merely chosen bound.
  opaque
    derivative : Fin N → P → P
    derivative i p = fst (witness i p)

    coefficient-derivative : (i : Fin N) (p : P) (v : Mon)
      → C.coefficient (derivative i p) v ≡ G.δ i (C.coefficient p) v
    coefficient-derivative i p = snd (witness i p)

    coefficient-shift : (i : Fin N) (p : P) (v : Mon)
      → C.coefficient (derivative i p) v
        ≡ (if Gradient.bit (V.lookup i v) then false else C.coefficient p (bump i v))
    coefficient-shift i p v = coefficient-derivative i p v ∙ formula i (C.coefficient p) v

    equation : (i : Fin N) (p q : P)
      → (∀ v → G.δ i (C.coefficient p) v ≡ C.coefficient q v)
      → derivative i p ≡ q
    equation i p q same = C.separates (derivative i p) q
      (λ v → coefficient-derivative i p v ∙ same v)

    zero : (i : Fin N) → derivative i z ≡ z
    zero i = equation i z z (δ-zero i)

    add : (i : Fin N) (p q : P) → derivative i (p ⊞ q) ≡ derivative i p ⊞ derivative i q
    add i p q = C.separates (derivative i (p ⊞ q)) (derivative i p ⊞ derivative i q) λ v →
      coefficient-derivative i (p ⊞ q) v ∙ δ-add i (C.coefficient p) (C.coefficient q) v
        ∙ sym (cong₂ _⊕_ (coefficient-derivative i p v) (coefficient-derivative i q v))
