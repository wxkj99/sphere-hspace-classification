{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileSumNatural where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Algebra.CommRing
import Hopf.MilnorZetaProfileSums as Sums

private variable ℓ ℓ' : Level

sum-linear : (R : CommRing ℓ) (S : CommRing ℓ') (f : fst R → fst S)
  → f (CommRingStr.0r (snd R)) ≡ CommRingStr.0r (snd S)
  → (∀ a b → f (CommRingStr._+_ (snd R) a b) ≡ CommRingStr._+_ (snd S) (f a) (f b))
  → ∀ N terms → f (Sums.At.sum R N terms) ≡ Sums.At.sum S N (λ i → f (terms i))
sum-linear R S f f0 fadd zero terms = f0
sum-linear R S f f0 fadd (suc N) terms = fadd (terms fz) (Sums.At.sum R N (λ i → terms (fs i)))
  ∙ cong (CommRingStr._+_ (snd S) (f (terms fz)))
    (sum-linear R S f f0 fadd N (λ i → terms (fs i)))

sum-hom : {R : CommRing ℓ} {S : CommRing ℓ'} (f : CommRingHom R S)
  → ∀ N terms → fst f (Sums.At.sum R N terms) ≡ Sums.At.sum S N (λ i → fst f (terms i))
sum-hom {R = R} {S = S} f = sum-linear R S (fst f) (IsCommRingHom.pres0 (snd f)) (IsCommRingHom.pres+ (snd f))
