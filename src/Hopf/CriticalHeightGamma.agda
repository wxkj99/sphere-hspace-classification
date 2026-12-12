module Hopf.CriticalHeightGamma where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; ⊕-identityʳ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.RelationDefinitions
open import Hopf.RelationRows using (Colon)
open import Hopf.HeightInductionPairing using (oo; xt)
open import Hopf.HeightCycleFold
import Hopf.HeightInductionSupport as Support
import Hopf.HeightInductionAction as Action
import Hopf.HeightPairingTotal as Pairing
import Hopf.HeightPairingRelations as Relations
import Hopf.HeightPairingNormalized as Normalized
import Hopf.HeightCycleFirst as First
import Hopf.CriticalHeightAlgebra as Algebra
import Hopf.CriticalHeightAlgebraBit as Bit
import Hopf.SquareTwoTotal as T
open T using (embed; _⋆_)

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily)
  (cert : Support.Height.FiniteAdem j) (col : Colon (suc j)) where
  module A = Algebra.At j large Z
  module X = A.Expansion col
  module B = Bit.At j large Z cert
  module H = Action.Certified j cert
  module P = Pairing.Certified j cert
  module R = Relations.Certified j cert
  module S = Support.Height.Certified j cert
  module Fold = WithUnit false _⊕_ (λ _ → refl) ⊕-identityʳ
  h = pow2 j
  h₂ = pow2 (suc j)

  private
    point = A.distinguished
    a = X.coefficients
    f : J (suc j) → Bool
    f t = P.entry (First.first (scaled Z a t)) oo xt

    weight-hit : ∀ (t : J (suc j)) → jOf t ≤ j → ∀ e → e + 1 ≡ weight t
      → e ≡ h → (iOf t ≡ 0) × (jOf t ≡ j)
    weight-hit t bound e degree same with ≤-split bound
    ... | inl below = E.rec (<-irrefl (subst (_≤ h) weight-path small))
      where
      weight-path : weight t ≡ suc h
      weight-path = sym degree ∙ cong (_+ 1) same ∙ +-comm h 1
      small : weight t ≤ h
      small = ≤-trans (≤-+-≤ (pow2-mono (i≤j t)) ≤-refl) (pow2-mono below)
    ... | inr row = left (iOf t) weight-path , row
      where
      weight-path : weight t ≡ suc h
      weight-path = sym degree ∙ cong (_+ 1) same ∙ +-comm h 1
      left : ∀ i → pow2 i + pow2 (jOf t) ≡ suc h → i ≡ 0
      left zero path = refl
      left (suc i) path = E.rec (<-irrefl
        (subst (2 + h ≤_) (cong (pow2 (suc i) +_) (sym (cong pow2 row)) ∙ path)
          (≤-+ʳ (pow2-mono {1} {suc i} (suc-≤-suc zero-≤)))))

    selected : f point ≡ H.gammaBit X.Gamma
    selected = cong (λ x → P.entry x oo xt)
      (Relations.scaled-first (suc j) Z a point h (+-comm h 1)
        ∙ cong (_⋆ embed y) (sym (T.embed-cast A.gamma-degree (a point))))
      ∙ S.isolate X.Gamma y (Normalized.normalized-coordinate j large Z cert A.gap₀)
      where y = fst (cycles Z 0 j zero-≤ A.gap₀) 0 zero-≤ h (+-comm h 1)

    on : ∀ t → iOf t ≡ 0 → jOf t ≡ j → f t ≡ H.gammaBit X.Gamma
    on t first last = cong f (index-path t point first last) ∙ selected

    off : ∀ t → jOf t ≤ j → ¬ ((iOf t ≡ 0) × (jOf t ≡ j)) → f t ≡ false
    off t bound apart = choose (≤Dec 1 (weight t))
      where
      positive : 2 ≤ weight t
      positive = ≤-+-≤ (pow2-positive (iOf t)) (pow2-positive (jOf t))
      small : weight t ≤ h₂
      small = ≤-+-≤ (pow2-mono (≤-trans (i≤j t) bound)) (pow2-mono bound)
      choose : Dec (1 ≤ weight t) → f t ≡ false
      choose (no absent) = E.rec (absent (≤-trans (≤-suc ≤-refl) positive))
      choose (yes (e , p)) = cong (λ x → P.entry x oo xt)
        (Relations.scaled-first (suc j) Z a t e p)
        ∙ P.product-off-first
          (pred-≤-pred (subst (2 ≤_) (sym p ∙ +-comm e 1) positive))
          (subst (_≤ h₂) (sym p ∙ +-comm e 1) small)
          (λ equal → apart (weight-hit t bound e p equal))
          (a t) (fst (cycles Z (iOf t) (jOf t) (i≤j t) (gap t)) 0 zero-≤ e p) xt

    prefix-pairing : B.terminal (First.first (A.R.prefixSum a j ≤-sucℕ)) ≡ H.gammaBit X.Gamma
    prefix-pairing = R.prefix-entry (suc j) j ≤-sucℕ Z a oo xt
      ∙ Fold.prefix-hit (suc j) j ≤-sucℕ A.gap₀ f (H.gammaBit X.Gamma) on off

  opaque
    gamma-on : H.gammaBit X.Gamma ≡ true
    gamma-on = sym prefix-pairing
      ∙ cong (λ v → B.terminal (First.first v)) X.expands
      ∙ cong B.terminal (First.first-extend ≤-sucℕ A.oldPart)
      ∙ B.old-bit
