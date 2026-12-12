{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionTransgressionGenerators where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_<_; _≤_; isProp≤)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import LW.CohBase using (H)
open import Hopf.Dimensions using (pow2)
open import Hopf.StableRecognitionIndices using (Gen; gdegree; Weight; rawWord)
open import Hopf.StableRecognition using (K; ι; generator)
import Hopf.RawCompatibility as RC
import Hopf.StableRecognitionTransgression as Words
import Hopf.StableRecognitionTransgressionPower as Powers
import Hopf.StableRecognitionCohomologyTotal as Total

-- Restrict the existing word bijection by the actual higher degree, and
-- identify the higher class with the named generator used by chi.
-- This has no spectral-sequence input and asserts no generation theorem.
module Successor (n : ℕ) (positive : 0 < n) where
  private
    module W = Words.Successor n positive
    module P = Powers.Successor n positive
    module T = Total.On (K (suc n))

  Index : Type
  Index = ℕ × Gen n

  higher-degree : Index → ℕ
  higher-degree (s , x) = suc (pow2 s · gdegree x)

  degree : (z : Index) → gdegree (W.forward z) ≡ higher-degree z
  degree (s , x) = cong (λ w → suc n + Weight w) (W.word-β s x)
    ∙ cong suc (W.transgression-degree s (fst x))

  BoundedIndex : ℕ → Type
  BoundedIndex D = Σ[ z ∈ Index ] (higher-degree z ≤ D)

  BoundedGenerator : ℕ → Type
  BoundedGenerator D = Σ[ x ∈ Gen (suc n) ] (gdegree x ≤ D)

  bounded-index-iso : (D : ℕ) → Iso (BoundedIndex D) (BoundedGenerator D)
  Iso.fun (bounded-index-iso D) (z , bound) = W.forward z ,
    subst (_≤ D) (sym (degree z)) bound
  Iso.inv (bounded-index-iso D) (x , bound) = z ,
    subst (_≤ D) (sym (cong gdegree (Iso.sec W.J-index-iso x)) ∙ degree z)
      bound
    where
    z : Index
    z = Iso.inv W.J-index-iso x
  Iso.sec (bounded-index-iso D) (x , bound) =
    Σ≡Prop (λ _ → isProp≤) (Iso.sec W.J-index-iso x)
  Iso.ret (bounded-index-iso D) (z , bound) =
    Σ≡Prop (λ _ → isProp≤) (Iso.ret W.J-index-iso z)

  opaque
    generator-value : (s : ℕ) (x : Gen n)
      → subst (λ d → H d (K (suc n))) (degree (s , x))
          (generator (W.forward (s , x)))
      ≡ P.higher-class s x
    generator-value s x = T.injective
      (T.embed-cast (degree (s , x)) (generator (W.forward (s , x)))
      ∙ cong (λ w → T.embed (RC.eval (suc n) (rawWord w) (ι (suc n))))
          (W.word-β s x)
      ∙ sym (T.embed-cast (cong suc (W.transgression-degree s (fst x)))
          (RC.eval (suc n) (rawWord (W.Jword s (fst x))) (ι (suc n)))))
