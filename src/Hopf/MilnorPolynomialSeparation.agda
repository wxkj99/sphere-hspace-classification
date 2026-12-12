{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSeparation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.List.Base using (length)
open import Cubical.Data.List.Properties using (cons-inj₁; cons-inj₂)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Vec.Properties using (module VecPath)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (false; true; _⊕_)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionIndices using (evalAdm)
open import Hopf.MilnorDyadicTrajectories using (Above; parityCoefficient)
open import Hopf.MilnorAdmissibleTargets using (targets; targets-diagonal; targets-above-zero)
open import Hopf.MilnorWordOrder using (word-compare; above-trans)
open import Hopf.MilnorPolynomialLinear using (list)
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorProfileAdmissibles as Profile
import Hopf.MilnorTriangularLists as Triangle
import Hopf.StableRecognitionActualCoefficients as Actual

list-length : ∀ {N} (xs : V.Vec ℕ N) → length (list xs) ≡ N
list-length V.[] = refl
list-length (x V.∷ xs) = cong suc (list-length xs)

list-injective : ∀ {N} (xs ys : V.Vec ℕ N) → list xs ≡ list ys → xs ≡ ys
list-injective V.[] V.[] same = refl
list-injective (x V.∷ xs) (y V.∷ ys) same = cong₂ V._∷_ (cons-inj₁ same)
  (list-injective xs ys (cons-inj₂ same))

module At (N : ℕ) where
  open Polynomial.At N

  word-injective : ∀ xs ys → word xs ≡ word ys → xs ≡ ys
  word-injective xs ys same = list-injective xs ys
    (Profile.word-injective (list xs) (list ys) (list-length xs ∙ sym (list-length ys)) same)

  Before : Mon → Mon → Type
  Before xs ys = Above (word ys) (word xs)

  compare : ∀ xs ys → (xs ≡ ys) ⊎ (Before xs ys ⊎ Before ys xs)
  compare xs ys with word-compare (word xs) (word ys)
    (Profile.word-admissible (list xs)) (Profile.word-admissible (list ys))
  ... | inl same = inl (word-injective xs ys same)
  ... | inr (inl high) = inr (inr high)
  ... | inr (inr high) = inr (inl high)

  entry : Mon → Mon → Cubical.Data.Bool.Bool
  entry xs ys = Actual.coefficient (degree ys) (profile xs) (evalAdm (index ys))

  diagonal : ∀ xs → entry xs xs ≡ true
  diagonal xs = Actual.on-admissible (degree xs) (profile xs) (index xs)
    ∙ cong (parityCoefficient (word xs)) (sym (Profile.word-targets (list xs)))
    ∙ targets-diagonal (word xs) (Profile.word-admissible (list xs))

  triangular : ∀ xs ys → Before xs ys → entry xs ys ≡ false
  triangular xs ys high = Actual.on-admissible (degree ys) (profile xs) (index ys)
    ∙ cong (parityCoefficient (word ys)) (sym (Profile.word-targets (list xs)))
    ∙ targets-above-zero (word xs) (Profile.word-admissible (list xs)) (word ys) high

  module O = Triangle.Ordered Mon (VecPath.discreteA→discreteVecA discreteℕ N)
    Before (λ xy yz → above-trans yz xy) compare
  module M = O.Matrix entry diagonal triangular

  opaque
    zero-kernel : ∀ p → (∀ n a → evaluate n p a ≡ false) → p ≡ z
    zero-kernel p gone = PT.rec (setP p z) finish (span p)
      where
      finish : (Σ[ xs ∈ Cubical.Data.List.Base.List Mon ] (sumPoly xs ≡ p)) → p ≡ z
      finish (xs , same) = sym same ∙ cong realize (M.zero-kernel Q.[ xs ] λ ys →
        sym (eval-list (degree ys) xs (evalAdm (index ys)))
          ∙ cong (λ q → evaluate (degree ys) q (evalAdm (index ys))) same
          ∙ gone (degree ys) (evalAdm (index ys)))
