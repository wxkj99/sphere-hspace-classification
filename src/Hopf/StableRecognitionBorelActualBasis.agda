{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelActualBasis where

-- Instantiate the finite model with the actual bounded higher
-- generators.  Its factor labels are their inverse J indices.  The
-- target generator enumeration is used unchanged, so no hidden
-- permutation-invariance assumption about finite sums is needed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using
  (ℕ; zero; suc; predℕ; _+_; _·_; ·-identityˡ; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.SumFin as Fin
import Cubical.Data.Empty as Empty
open import LW.CohBase using (H)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.StableRecognitionIndices using (Gen; Mon; gdegree)
open import Hopf.StableRecognition using (K; generator; classOf; χ)
open import Hopf.StableRecognitionSums using (F₂; relabel; relabelIso)
open import Hopf.StableRecognitionBorelSubbasis using (All)
import Hopf.StableRecognitionBorelBottom as Bottom
import Hopf.StableRecognitionBorelCountdown as Pages
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionMonomialExponents as Monomials
import Hopf.StableRecognitionTransgressionGenerators as Generators
import Hopf.StableRecognitionTransgressionMonomials as Transgression
import Hopf.StableRecognitionCohomologyTotal as Total

private
  suc-pred-positive : (n : ℕ) → 0 < n → suc (predℕ n) ≡ n
  suc-pred-positive zero positive = Empty.rec (¬-<-zero positive)
  suc-pred-positive (suc n) positive = refl

import Hopf.StableRecognitionBorelActualPool as Actual

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  open Actual.At m positive Q public
  module Y = Transgression.Successor m positive
  private module T = Total.On (K (suc m))

  y-value : Index → T.Total
  y-value x = T.embed (Y.index-value (fst (dyadic-index x)))

  opaque
    y-generator : (x : Index) → y-value x ≡ T.embed (generator (fst x))
    y-generator x = Y.index-generator-total (fst (dyadic-index x))
      ∙ cong (λ (y : Index) → T.embed (generator (fst y)))
        (Iso.sec (G.bounded-index-iso (suc Q)) x)

  y-product : ∀ k → (Fin.Fin k → Index) → (Fin.Fin k → ℕ) → T.Total
  y-product zero name e = T.one
  y-product (suc k) name e = T.power (e (inl tt)) (y-value (name (inl tt)))
    T.⊗ y-product k (λ i → name (inr i)) (λ i → e (inr i))

  private
    product-generators : ∀ k name e → y-product k name e ≡ Target.finite-product k name e
    product-generators zero name e = refl
    product-generators (suc k) name e = cong₂ T._⊗_
      (cong (T.power (e (inl tt))) (y-generator (name (inl tt))))
      (product-generators k (λ i → name (inr i)) (λ i → e (inr i)))

  -- Maps in every degree are required at the D+1 outgoing guard.
  -- Surjectivity onto all original monomials is asserted only below
  -- by Degree, where d <= D.  No exponent truncation is performed.
  module AnyDegree (d : ℕ) where
    module Eval = Y.At d

    original-monomial : BottomBasis d → Mon (suc m) d
    original-monomial b = Target.original
      (Iso.inv (Target.W.homogeneous-iso d) (Iso.fun (bottom-exponents d) b))

    y-monomial : BottomBasis d → Y.Monomial d
    y-monomial b = Iso.inv (Y.monomial-iso d) (original-monomial b)

    y-sum : F₂ (BottomBasis d) → F₂ (Y.Monomial d)
    y-sum = relabel y-monomial

    original-sum : F₂ (BottomBasis d) → F₂ (Mon (suc m) d)
    original-sum v = Iso.fun Eval.basis-iso (y-sum v)

    evaluate : F₂ (BottomBasis d) → H d (K (suc m))
    evaluate v = Eval.evaluate (y-sum v)

    triangle : ∀ v → evaluate v ≡ χ (suc m) d (original-sum v)
    triangle v = Eval.triangle (y-sum v)

    opaque
      unfolding number enumeration
      actual-y-powers : (b : BottomBasis d)
        → T.embed (Y.monomial-value (y-monomial b))
          ≡ y-product number B.name
            (λ i → fst (Iso.fun (bottom-exponents d) b) (B.name i))
      actual-y-powers b = cong T.embed (Y.monomial-alignment (y-monomial b))
        ∙ cong (λ v → T.embed (classOf v))
          (Iso.sec (Y.monomial-iso d) (original-monomial b))
        ∙ Target.actual-product (Iso.fun (bottom-exponents d) b)
        ∙ sym (product-generators number B.name
          (λ i → fst (Iso.fun (bottom-exponents d) b) (B.name i)))

  module Degree (d : ℕ) (range : d ≤ suc Q) where
    module Eval = Y.At d

    y-monomial-iso : Iso (BottomBasis d) (Y.Monomial d)
    y-monomial-iso = compIso (bottom-basis-iso d range) (invIso (Y.monomial-iso d))

    y-sum-iso : Iso (F₂ (BottomBasis d)) (F₂ (Y.Monomial d))
    y-sum-iso = relabelIso y-monomial-iso

    bottom-sum-iso : Iso (F₂ (BottomBasis d)) (F₂ (Mon (suc m) d))
    bottom-sum-iso = compIso y-sum-iso Eval.basis-iso

    evaluate : F₂ (BottomBasis d) → H d (K (suc m))
    evaluate v = Eval.evaluate (Iso.fun y-sum-iso v)

    triangle : ∀ v → evaluate v ≡ χ (suc m) d (Iso.fun bottom-sum-iso v)
    triangle v = Eval.triangle (Iso.fun y-sum-iso v)

    opaque
      unfolding number enumeration
      actual-y-powers : (b : BottomBasis d)
        → T.embed (Y.monomial-value (Iso.fun y-monomial-iso b))
          ≡ y-product number B.name
            (λ i → fst (Iso.fun (bottom-exponents d) b) (B.name i))
      actual-y-powers b = cong T.embed (Y.monomial-alignment (Iso.fun y-monomial-iso b))
        ∙ cong (λ v → T.embed (classOf v)) (Iso.sec (Y.monomial-iso d) (Iso.fun (bottom-basis-iso d range) b))
        ∙ Target.actual-product (Iso.fun (bottom-exponents d) b)
        ∙ sym (product-generators number B.name
          (λ i → fst (Iso.fun (bottom-exponents d) b) (B.name i)))

    recognition : isEquiv evaluate → isEquiv (χ (suc m) d)
    recognition proof = subst isEquiv (funExt aligned) (snd composite)
      where
      composite : F₂ (Mon (suc m) d) ≃ H d (K (suc m))
      composite = compEquiv (isoToEquiv (invIso bottom-sum-iso)) (evaluate , proof)
      aligned : ∀ v → fst composite v ≡ χ (suc m) d v
      aligned v = triangle (Iso.inv bottom-sum-iso v) ∙ cong (χ (suc m) d) (Iso.sec bottom-sum-iso v)
