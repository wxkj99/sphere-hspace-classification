{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialParityBlocks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq; invEquiv)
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
import Hopf.MilnorPolynomialParityBlock as Blocks
open Blocks using (finiteMasks)

module At (N : ℕ) where
  open Polynomial.At N
  open Blocks.At N public

  sum : ∀ n → (F.Fin n → P) → P
  sum zero f = z
  sum (suc n) f = f F.fzero ⊞ sum n (λ i → f (F.fsuc i))

  coefficient-sum : ∀ n f v → C.coefficient (sum n f) v ≡ Boolean.sumFin n (λ i → C.coefficient (f i) v)
  coefficient-sum zero f v = refl
  coefficient-sum (suc n) f v = cong (C.coefficient (f F.fzero) v ⊕_)
    (coefficient-sum n (λ i → f (F.fsuc i)) v)

  opaque
    collect : (m : ℕ) → (Mask m N → P) → P
    collect m f = sum (finiteMasks m N .fst) (λ i → include m (invEq (finiteMasks m N .snd) i) (f (invEq (finiteMasks m N .snd) i)))

    collect-read : ∀ m f s v → C.coefficient (collect m f) (join m v s) ≡ C.coefficient (f s) v
    collect-read m f s v = coefficient-sum n terms (join m v s)
      ∙ Boolean.sumFin-only n (λ i → C.coefficient (terms i) (join m v s)) (e .fst s) (C.coefficient (f s) v)
        (cong (λ t → C.coefficient (include m t (f t)) (join m v s)) (retEq e s)
          ∙ coefficient-include m s (f s) v)
        (λ i apart → coefficient-other m (invEq e i) s
          (λ same → apart (sym (secEq e i) ∙ cong (e .fst) same)) (f (invEq e i)) v)
      where
      n : ℕ
      n = finiteMasks m N .fst
      e : Mask m N ≃ F.Fin n
      e = finiteMasks m N .snd
      terms : F.Fin n → P
      terms = λ i → include m (invEq e i) (f (invEq e i))

    decomposition : ∀ m p → collect m (λ s → block m s p) ≡ p
    decomposition m p = C.separates (collect m (λ s → block m s p)) p λ v →
      cong (C.coefficient (collect m (λ s → block m s p))) (sym (join-split m v))
      ∙ collect-read m (λ s → block m s p) (bits m v) (halves m v)
      ∙ coefficient-block m (bits m v) p (halves m v)
      ∙ cong (C.coefficient p) (join-split m v)

    collect-zero : ∀ m f → collect m f ≡ z → ∀ s → f s ≡ z
    collect-zero m f gone s = C.zero-kernel (f s) λ v →
      sym (collect-read m f s v) ∙ cong (λ p → C.coefficient p (join m v s)) gone

    collect-injective : ∀ m f g → collect m f ≡ collect m g → ∀ s → f s ≡ g s
    collect-injective m f g same s = C.separates (f s) (g s) λ v →
      sym (collect-read m f s v) ∙ cong (λ p → C.coefficient p (join m v s)) same ∙ collect-read m g s v
