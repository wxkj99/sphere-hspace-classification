{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelSquarefree where

-- The actual Mon m q basis, not a replacement abstract polynomial
-- basis, is identified with squarefree dyadic choices.  Its classOf
-- evaluation is the cup product of the actual dyadic classes selected
-- by the bits.  Only the finite generator set is bounded.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using
  (ℕ; zero; suc; _+_; _·_; ·-identityʳ; ·-distribˡ; ·-distribʳ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Vec.Base using ([]; _∷_; lookup)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.SumFin as Fin
import Cubical.Data.FinData as Digit
open import Cubical.Relation.Nullary using (¬_)
open import LW.CohBase using (H)
open import Hopf.Dimensions using (pow2)
open import Hopf.StableRecognitionIndices using (Mon; gdegree)
open import Hopf.StableRecognition using (K; generator; classOf)
open import Hopf.StableRecognitionBorelBinary using (Digits; value; value-false; value-true)
import Hopf.StableRecognitionBorelBinaryFamily as Binary
import Hopf.StableRecognitionMonomialExponents as Monomials
import Hopf.StableRecognitionCohomologyTotal as Total
import Hopf.StableRecognitionTransgressionPower as Powers

module Evaluation (X : Type) where
  private
    module T = Total.On X
    module P = Powers.Powers X

    double-product : ∀ k w → (k + k) · w ≡ k · (w + w)
    double-product k w = sym (·-distribʳ k k w) ∙ ·-distribˡ k w w

  product : ∀ {t d} → (s : ℕ) → Digits t → H d X → T.Total
  product s [] a = T.one
  product s (false ∷ bs) a = product (suc s) bs a
  product {d = d} s (true ∷ bs) a = T.embed (P.dyadic s d a) T.⊗ product (suc s) bs a

  opaque
    power-product : ∀ {t d} (s : ℕ) (bs : Digits t) (a : H d X)
      → T.power (value bs · pow2 s) (T.embed a) ≡ product s bs a
    power-product s [] a = refl
    power-product s (false ∷ bs) a =
      cong (λ k → T.power k (T.embed a))
        (cong (_· pow2 s) (value-false bs) ∙ double-product (value bs) (pow2 s))
      ∙ power-product (suc s) bs a
    power-product {d = d} s (true ∷ bs) a =
      cong (λ k → T.power k (T.embed a))
        (cong (_· pow2 s) (value-true bs)
          ∙ cong (pow2 s +_) (double-product (value bs) (pow2 s)))
      ∙ sym (T.power-add (pow2 s) (value bs · pow2 (suc s)) (T.embed a))
      ∙ cong₂ T._⊗_ (sym (P.normal s d a)) (power-product (suc s) bs a)

    from-exponent : ∀ {t d} (bs : Digits t) (a : H d X)
      → T.power (value bs) (T.embed a) ≡ product zero bs a
    from-exponent bs a = cong (λ k → T.power k (T.embed a)) (sym (·-identityʳ (value bs)))
      ∙ power-product zero bs a

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  module M = Monomials.At m Q
  private
    module T = Total.On (K m)
    module V = Evaluation (K m)

    positive-weight : (x : M.Index) → 0 < gdegree (fst x)
    positive-weight x = <≤-trans positive ≤SumLeft

  module B = Binary.On M.Index M.number M.enumeration Q (λ x → gdegree (fst x)) positive-weight

  Squarefree : ℕ → Type
  Squarefree = B.HomogeneousBits

  monomial-squarefree-iso : ∀ q → q ≤ Q → Iso (Mon m q) (Squarefree q)
  monomial-squarefree-iso q range =
    compIso (M.monomial-exponent-iso q range) (B.homogeneous-iso q range)

  representative : ∀ {q} → Squarefree q → Mon m q
  representative {q} (bs , grade) = M.original
    (Iso.inv (M.W.homogeneous-iso q) (B.decode bs , B.decode-degree bs ∙ grade))

  representative-is-inverse : ∀ q (range : q ≤ Q) (b : Squarefree q)
    → representative b ≡ Iso.inv (monomial-squarefree-iso q range) b
  representative-is-inverse q range b = refl

  finite-product : ∀ k → (Fin.Fin k → M.Index) → B.Bits → T.Total
  finite-product zero name bs = T.one
  finite-product (suc k) name bs = V.product zero (bs (name (inl tt))) (generator (fst (name (inl tt))))
    T.⊗ finite-product k (λ i → name (inr i)) bs

  squarefree-value : B.Bits → T.Total
  squarefree-value bs = finite-product M.number (invEq M.enumeration) bs

  private
    exponent-products : ∀ k name bs
      → M.finite-product k name (λ i → B.decode bs (name i)) ≡ finite-product k name bs
    exponent-products zero name bs = refl
    exponent-products (suc k) name bs = cong₂ T._⊗_
      (V.from-exponent (bs (name (inl tt))) (generator (fst (name (inl tt)))))
      (exponent-products k (λ i → name (inr i)) bs)

  opaque
    actual-squarefree-product : ∀ {q} (b : Squarefree q)
      → T.embed (classOf (representative b)) ≡ squarefree-value (fst b)
    actual-squarefree-product (bs , grade) =
      M.actual-product (B.decode bs , B.decode-degree bs ∙ grade)
      ∙ exponent-products M.number (invEq M.enumeration) bs

  outside-zero : ∀ {q} → q ≤ Q → (b : Squarefree q)
    → (x : M.Index) (j : Digit.Fin (suc Q)) → ¬ (pow2 (Digit.toℕ j) · gdegree (fst x) ≤ Q)
    → lookup j (fst b x) ≡ false
  outside-zero range (bs , grade) = B.outside-zero bs (subst (_≤ Q) (sym grade) range)

  selected-index : ∀ {q} → q ≤ Q → (b : Squarefree q)
    → (x : M.Index) (j : Digit.Fin (suc Q)) → lookup j (fst b x) ≡ true
    → suc (pow2 (Digit.toℕ j) · gdegree (fst x)) ≤ suc Q
  selected-index range (bs , grade) x j chosen = suc-≤-suc
    (≤-trans (B.selected-total-bound bs x j chosen) (subst (_≤ Q) (sym grade) range))
