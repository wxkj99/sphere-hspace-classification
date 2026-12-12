{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLoopCollect where

-- The actual integral pairing coordinate and the decoder's unswapped
-- outer-loop collector are the same pointed map, with the displayed
-- natural-number path retained.  No permutation of loop variables is
-- used in this comparison.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω→)
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionBorelLoopFlatten as Flatten
import Hopf.StableRecognitionFiniteLoopConcatenation as Concatenate
import Hopf.StableRecognitionLongRelativeLES as Identity
open import Hopf.StableRecognitionFiniteDecoderStep using (height-suc)

zero-height : (k : ℕ) → Height.height k zero ≡ k
zero-height zero = refl
zero-height (suc k) = height-suc k zero ∙ cong suc (zero-height k)

count : (k l : ℕ) → Height.height k l ≡ l + k
count k zero = zero-height k
count k (suc l) = height-suc k l ∙ cong suc (count k l)

module At (Z : Pointed₀) where
  private
    module F = Flatten.At Z

  zero-path : (k : ℕ)
    → PathP (λ i → (Ω^ k) Z →∙ (Ω^ (zero-height k i)) Z)
        (F.flatten k zero) (id∙ ((Ω^ k) Z))
  zero-path zero = refl
  zero-path (suc k) = subst2
    (λ initial final → PathP
      (λ i → (Ω^ (suc k)) Z →∙ (Ω^ (zero-height (suc k) i)) Z)
      initial final)
    (sym (∘∙-idˡ (F.flatten k 1)))
    (Identity.loop-identity ((Ω^ k) Z))
    (compPathP'
      {B = λ d → (Ω^ (suc k)) Z →∙ (Ω^ d) Z}
      {p = height-suc k zero} {q = cong suc (zero-height k)}
      (F.outer-loop k zero) (λ i → Ω→ (zero-path k i)))

  collect-path : (k l : ℕ)
    → PathP (λ i → (Ω^ l) ((Ω^ k) Z) →∙ (Ω^ (count k l i)) Z)
        (F.flatten k l) (Concatenate.collect k l Z)
  collect-path k zero = zero-path k
  collect-path k (suc l) = compPathP'
    {B = λ d → (Ω^ (suc l)) ((Ω^ k) Z) →∙ (Ω^ d) Z}
    {p = height-suc k l} {q = cong suc (count k l)}
    (F.outer-loop k l) (λ i → Ω→ (collect-path k l i))

  transported : (k l : ℕ)
    → subst (λ d → (Ω^ l) ((Ω^ k) Z) →∙ (Ω^ d) Z)
        (count k l) (F.flatten k l)
      ≡ Concatenate.collect k l Z
  transported k l = fromPathP (collect-path k l)

  product-count : (k m : ℕ)
    → suc (suc (Height.height k m)) ≡ suc (suc m) + k
  product-count k m = sym (Flatten.height-two k m) ∙ count k (suc (suc m))

  product-path : (k m : ℕ)
    → PathP (λ i → (Ω^ (suc (suc m))) ((Ω^ k) Z)
      →∙ (Ω^ (product-count k m i)) Z)
        (F.loop-flatten k m) (Concatenate.collect k (suc (suc m)) Z)
  product-path k m = compPathP'
    {B = λ d → (Ω^ (suc (suc m))) ((Ω^ k) Z) →∙ (Ω^ d) Z}
    {p = sym (Flatten.height-two k m)} {q = count k (suc (suc m))}
    (λ i → F.flatten-path k m (~ i)) (collect-path k (suc (suc m)))
