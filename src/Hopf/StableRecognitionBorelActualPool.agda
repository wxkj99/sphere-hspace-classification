{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelActualPool where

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
open import Hopf.StableRecognitionSums using (F₂; relabelIso)
open import Hopf.StableRecognitionBorelSubbasis using (All)
import Hopf.StableRecognitionBorelBottom as Bottom
import Hopf.StableRecognitionBorelCountdown as Pages
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionMonomialExponents as Monomials
import Hopf.StableRecognitionTransgressionGenerators as Generators

private
  suc-pred-positive : (n : ℕ) → 0 < n → suc (predℕ n) ≡ n
  suc-pred-positive zero positive = Empty.rec (¬-<-zero positive)
  suc-pred-positive (suc n) positive = refl

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  module Target = Monomials.At (suc m) (suc Q)
  module G = Generators.Successor m positive

  Index : Type
  Index = Target.Index

  -- Keep the concrete finite enumeration behind a small interface.
  -- Its combinatorial proof must not be repeatedly normalized while
  -- instantiating the tensor basis and its graded subspaces.
  opaque
    number : ℕ
    number = Target.number

    enumeration : Index ≃ Fin.Fin number
    enumeration = Target.enumeration

  dyadic-index : Index → G.BoundedIndex (suc Q)
  dyadic-index = Iso.inv (G.bounded-index-iso (suc Q))

  fiber-weight : Index → ℕ
  fiber-weight x = pow2 (fst (fst (dyadic-index x))) · gdegree (snd (fst (dyadic-index x)))

  target-weight : (x : Index) → gdegree (fst x) ≡ suc (fiber-weight x)
  target-weight x = sym (cong (λ y → gdegree (fst y)) (Iso.sec (G.bounded-index-iso (suc Q)) x))
    ∙ G.degree (fst (dyadic-index x))

  private
    positive-power : (s : ℕ) (x : Gen m) → 0 < pow2 s · gdegree x
    positive-power s x = <≤-trans (<≤-trans positive ≤SumLeft)
      (subst (_≤ pow2 s · gdegree x) (·-identityˡ (gdegree x))
        (≤-·ʳ {k = gdegree x} (pow2-positive s)))

  positive-weight : (x : Index) → 0 < fiber-weight x
  positive-weight x = positive-power (fst (fst (dyadic-index x))) (snd (fst (dyadic-index x)))

  opaque
    offset : Index → ℕ
    offset x = predℕ (fiber-weight x)

    offset-weight : (x : Index) → suc (offset x) ≡ fiber-weight x
    offset-weight x = suc-pred-positive (fiber-weight x) (positive-weight x)

  offset-bound : (x : Index) → offset x < Q
  offset-bound x = subst (_≤ Q) (sym (offset-weight x)) (pred-≤-pred (snd (dyadic-index x)))

  module B = Bottom.Family Index number enumeration offset

  private
    pool-bound : ∀ k name → All (λ e → e < Q) (B.pool-for k name)
    pool-bound zero name = tt
    pool-bound (suc k) name = offset-bound (name (inl tt)) , pool-bound k (λ i → name (inr i))

  precise-terminal : Pages.advance Q B.pool ≡ []
  precise-terminal = Pages.eventual-empty Q B.pool (pool-bound number B.name)

  opaque
    unfolding number enumeration
    exponent-degree : (e : B.Exponents) → B.exponent-degree e ≡ Target.W.exponent-degree e
    exponent-degree e = cong Fin.totalSum (funExt λ i →
      cong (e (B.name i) ·_) (cong suc (offset-weight (B.name i)) ∙ sym (target-weight (B.name i))))

  exponent-iso : (d : ℕ) → Iso (B.HomogeneousExponents d) (Target.W.HomogeneousExponents d)
  Iso.fun (exponent-iso d) (e , grade) = e , sym (exponent-degree e) ∙ grade
  Iso.inv (exponent-iso d) (e , grade) = e , exponent-degree e ∙ grade
  Iso.sec (exponent-iso d) (e , grade) = Σ≡Prop (λ _ → isSetℕ _ _) refl
  Iso.ret (exponent-iso d) (e , grade) = Σ≡Prop (λ _ → isSetℕ _ _) refl

  BottomBasis : ℕ → Type
  BottomBasis d = Graded.At.C.Basis 1 (Pages.labels 1 B.pool) d 0

  bottom-exponents : ∀ d → Iso (BottomBasis d) (Target.W.HomogeneousExponents d)
  bottom-exponents d = compIso (B.bottom-exponent-iso d) (exponent-iso d)

  bottom-basis-iso : ∀ d → d ≤ suc Q → Iso (BottomBasis d) (Mon (suc m) d)
  bottom-basis-iso d range = compIso (bottom-exponents d) (invIso (Target.monomial-exponent-iso d range))

