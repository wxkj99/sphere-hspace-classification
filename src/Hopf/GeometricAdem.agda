{-# OPTIONS --safe #-}
module Hopf.GeometricAdem where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H)
import Hopf.AdemPresentation as A
import Hopf.RawCompatibility as RC
open import Hopf.GeometricAdemScalar using (kernel-out)
open import Hopf.GeometricAdemRows
open import Hopf.GeometricAdemPolynomial using (module Rows)

-- The coefficient q_i is the actual graded composite Sq^(d-i) Sq^i,
-- not a class modulo Adem. The arbitrary extension outside [0,d] isn't used.
word : (d i : ℕ) → A.Raw d
word d i with ≤Dec i d
... | yes p = subst A.Raw (≤-∸-+-cancel p) (A.mul (A.sq (d ∸ i)) (A.sq i))
... | no _ = A.nul

private
  word-in : ∀ d i (p : i ≤ d) → word d i ≡ subst A.Raw (≤-∸-+-cancel p) (A.mul (A.sq (d ∸ i)) (A.sq i))
  word-in d i p with ≤Dec i d
  ... | yes h = cong (λ v → subst A.Raw (≤-∸-+-cancel v) (A.mul (A.sq (d ∸ i)) (A.sq i))) (isProp≤ h p)
  ... | no ne = Empty.rec (ne p)

  word-hit : ∀ a b → word (a + b) b ≡ A.mul (A.sq a) (A.sq b)
  word-hit a b = word-in d b ≤SumRight ∙ cong (λ s → subst A.Raw s w)
    (isSetℕ _ _ (≤-∸-+-cancel {m = b} {n = a + b} (≤SumRight {n = b} {k = a})) (cong (_+ b) path))
    ∙ fromPathP {A = λ t → A.Raw (path t + b)} (λ t → A.mul (A.sq (path t)) (A.sq b))
    where
    d = a + b
    w = A.mul (A.sq (d ∸ b)) (A.sq b)
    path = +∸ a b

module Degree {X : Type} (m d : ℕ) (x : H m X) where
  open Rows {X} (m + d) public
  q : ℕ → V
  q i = RC.eval m (word d i) x
  module Comparison = Compare d (λ i → i + i) (d ∸_) q

-- The sole geometric input. For every k compare the coefficients of z^k
-- in ∑ z^(2i)(1+z)^(d-i) q_i and ∑ z^(d-i)(1+z)^(2i) q_i.
-- These are *ordinary nonnegative-degree polynomials*; k is unrelated
-- to a particular Adem relation. In the homogeneous master identity set
-- v = 1+u and cancel the common source-degree factor (or clear it first).
MasterCoefficients : Type₁
MasterCoefficients = {X : Type} (m d : ℕ) (x : H m X) → Degree.Comparison.Coefficients m d x

private module Extract {X : Type} (m a b : ℕ) (range : a < b + b) (x : H m X) where
  d = a + b
  open Degree m d x
  module L = Comparison.L
  module R = Comparison.R
  f = residue a b

  -- Drop an upper interval of zeros from an inclusive sum.
  trim : ∀ h k (t : ℕ → V) → (∀ i → k < i → i ≤ h + k → t i ≡ z) → sum (h + k) t ≡ sum k t
  trim zero k t van = refl
  trim (suc h) k t van = cong₂ _⊞_ (trim h k t (λ i lo hi → van i lo (≤-suc hi)))
    (van (suc (h + k)) (suc-≤-suc (h , refl)) ≤-refl) ∙ E.rUnitₕ (m + d) (sum k t)

  misses : ∀ i → i ≤ d → ¬ (i ≡ b) → R.term f i ≡ z
  misses i p ne = cong (λ u → scale u (q i)) (right-miss a b (d ∸ i) i (≤-∸-+-cancel p) ne)
  hit : R.term f b ≡ q b
  hit = cong (λ u → scale u (q b)) (right-hit a b (d ∸ b) (≤-∸-+-cancel {m = b} {n = a + b} (≤SumRight {n = b} {k = a})))

  pick : ∀ k t → (∀ i → i < k → t i ≡ z) → sum k t ≡ t k
  pick zero t van = refl
  pick (suc k) t van = cong (_⊞ t (suc k)) (sum-path k (λ i p → van i (suc-≤-suc p)) ∙ sum-zero k)
    ∙ E.lUnitₕ (m + d) (t (suc k))

  right : R.row f ≡ RC.eval m (A.mul (A.sq a) (A.sq b)) x
  right = trim a b (R.term f) (λ i lo hi → misses i hi (λ e → <-irrefl (subst (b <_) e lo)))
    ∙ pick b (R.term f) (λ i lo → misses i (≤-trans (<-weaken lo) ≤SumRight) (λ e → <-irrefl (subst (_< b) e lo)))
    ∙ hit ∙ cong (λ w → RC.eval m w x) (word-hit a b)

  left-van : ∀ i → ¬ (i + i ≤ a) → L.term f i ≡ z
  left-van i ne = cong (λ u → scale u (q i)) (left-out a b (d ∸ i) i ne)

  left-term : ∀ i (p : i ≤ a) → L.term f i ≡ RC.eval m (A.ademTerm a b i p) x
  left-term i p with ≤Dec (i + i) a
  ... | no ne with A.choose₂ (b ∸ suc i) (a ∸ (i + i))
  ...   | true = left-van i ne
  ...   | false = left-van i ne
  left-term i p | yes h with A.choose₂ (b ∸ suc i) (a ∸ (i + i)) | left-in a b (d ∸ i) i (≤-∸-+-cancel (≤-trans p ≤SumLeft)) range h
  ...   | true | eq = cong (λ u → scale u (q i)) eq ∙ cong (λ w → RC.eval m w x) (word-in d i (≤-trans p ≤SumLeft))
  ...   | false | eq = cong (λ u → scale u (q i)) eq

  fold-path : ∀ k (s : ∀ i → i ≤ k → A.Raw d) → (∀ i (p : i ≤ k) → L.term f i ≡ RC.eval m (s i p) x)
    → sum k (L.term f) ≡ RC.eval m (A.fold≤ k A.add s) x
  fold-path zero s h = h 0 ≤-refl
  fold-path (suc k) s h = cong₂ _⊞_ (fold-path k (λ i p → s i (≤-suc p)) (λ i p → h i (≤-suc p))) (h (suc k) ≤-refl)

  left : L.row f ≡ RC.eval m (A.ademRhs a b) x
  left = cong (λ n → sum n (L.term f)) (+-comm a b)
    ∙ trim b a (L.term f) (λ i lo _ → left-van i (λ le → <-asym lo (≤-trans ≤SumLeft le)))
    ∙ fold-path a (A.ademTerm a b) left-term

  extract : Comparison.Coefficients → RC.eval m (A.mul (A.sq a) (A.sq b)) x ≡ RC.eval m (A.ademRhs a b) x
  extract c = sym right ∙ sym (Comparison.tested c (suc a) f (λ i hi → kernel-out a i 0 (b + b) hi)) ∙ left

from-master : MasterCoefficients → RC.GeometricAdem
from-master master m a b _ range x = Extract.extract m a b range x (master m (a + b) x)
