{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialParityBlock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq; invEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; isSetBool; _⊕_; ⊕-identityʳ)
open import Cubical.Data.Vec.Base using (Vec)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (isFinOrdUnit)
open import Cubical.Data.FinSet.Constructors using (isFinOrd×)
open import Cubical.Data.SumFin using (SumFin2≃Bool)
import Cubical.Data.SumFin as F
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.MilnorPrefixParity
import Hopf.MilnorFiniteBoolean as Boolean
import Hopf.MilnorPolynomialBox as Box
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialReindex as Reindex
import Hopf.MilnorPolynomialReindexCoefficients as ReindexCoefficients

opaque
  finiteMasks : ∀ m N → isFinOrd (Mask m N)
  finiteMasks zero N = isFinOrdUnit
  finiteMasks (suc m) zero = isFinOrdUnit
  finiteMasks (suc m) (suc N) = isFinOrd× Bool (2 , invEquiv SumFin2≃Bool) (Mask m N) (finiteMasks m N)

module At (N : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N
  module B = Box.At N

  private
    Realizes : (Mon → Bool) → Type
    Realizes f = Σ[ p ∈ P ] ((v : Mon) → C.coefficient p v ≡ f v)

    unique : ∀ f → isProp (Realizes f)
    unique f (p , hp) (q , hq) = Σ≡Prop (λ _ → isPropΠ λ _ → isSetBool _ _)
      (C.separates p q (λ v → hp v ∙ sym (hq v)))

    witness : (m : ℕ) (s : Mask m N) (p : P) → Realizes (λ v → C.coefficient p (join m v s))
    witness m s p = PT.rec (unique (λ v → C.coefficient p (join m v s)))
      (λ { (b , bounded) → B.realize-bounded b (λ v → C.coefficient p (join m v s))
        (λ v outside → bounded (join m v s) (λ small → outside (join-small m v s small))) }) (B.finite p)

  opaque
    block : (m : ℕ) → Mask m N → P → P
    block m s p = fst (witness m s p)

    coefficient-block : ∀ m s p v → C.coefficient (block m s p) v ≡ C.coefficient p (join m v s)
    coefficient-block m s p = snd (witness m s p)

  include : (m : ℕ) → Mask m N → P → P
  include m s = Reindex.Linear.map N N (λ v → join m v s)

  opaque
    coefficient-include : ∀ m s p v → C.coefficient (include m s p) (join m v s) ≡ C.coefficient p v
    coefficient-include m s = ReindexCoefficients.At.on-image N N (λ v → join m v s) (join-injective m s)

    coefficient-other : ∀ m s t → ¬ (s ≡ t) → ∀ p v → C.coefficient (include m s p) (join m v t) ≡ false
    coefficient-other m s t apart p v = ReindexCoefficients.At.outside N N (λ w → join m w s) p (join m v t)
      (λ w same → apart (mask-injective m w v s t same))

