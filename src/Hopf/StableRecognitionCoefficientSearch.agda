{-# OPTIONS --safe #-}
module Hopf.StableRecognitionCoefficientSearch where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order hiding (eq; _≟_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool using (_≟_)
open import Cubical.Data.Unit using (tt; isPropUnit)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (Discrete; yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetQuotients as Q
open import Hopf.GeometricAdemExtension using (zeroH)
open import Hopf.StableRecognitionIndices using (Adm)
open import Hopf.StableRecognitionTestSpace
open import Hopf.StableRecognitionDetection using (matrix; columns)
open import Hopf.StableRecognitionSeparation using (CoefficientWitness; Distinct; RowSeparation)

-- Search a bounded dependent family. An unequal entry carries its
-- original index and proof of the bound, so no representative is chosen.
private module Bounded (P : ℕ → Type) (Evidence : (n : ℕ) → P n → P n → Type) (test : (n : ℕ) (a b : P n) → (a ≡ b) ⊎ Evidence n a b) where

  Family : ℕ → Type
  Family n = (k : ℕ) → k ≤ n → P k

  Result : (n : ℕ) → Family n → Family n → Type
  Result n a b = ((k : ℕ) (le : k ≤ n) → a k le ≡ b k le)
    ⊎ (Σ[ k ∈ ℕ ] Σ[ le ∈ k ≤ n ] Evidence k (a k le) (b k le))

  search : (n : ℕ) (a b : Family n) → Result n a b
  search zero a b with test 0 (a 0 ≤-refl) (b 0 ≤-refl)
  ... | inr v = inr (0 , ≤-refl , v)
  ... | inl p = inl all
    where
    all : (k : ℕ) (le : k ≤ 0) → a k le ≡ b k le
    all zero le = cong (a 0) (isProp≤ le ≤-refl) ∙ p ∙ cong (b 0) (isProp≤ ≤-refl le)
    all (suc k) le = Empty.rec (¬-<-zero le)
  search (suc n) a b with search n (λ k le → a k (≤-suc le)) (λ k le → b k (≤-suc le))
  ... | inr (k , le , v) = inr (k , ≤-suc le , v)
  ... | inl low with test (suc n) (a (suc n) ≤-refl) (b (suc n) ≤-refl)
  ... | inr v = inr (suc n , ≤-refl , v)
  ... | inl last = inl all
    where
    endpoint : (le : suc n ≤ suc n) → a (suc n) le ≡ b (suc n) le
    endpoint le = cong (a (suc n)) (isProp≤ le ≤-refl) ∙ last
      ∙ cong (b (suc n)) (isProp≤ ≤-refl le)
    all : (k : ℕ) (le : k ≤ suc n) → a k le ≡ b k le
    all k le with ≤-split le
    ... | inl hlt = cong (a k) (isProp≤ le (≤-suc (pred-≤-pred hlt)))
      ∙ low k (pred-≤-pred hlt) ∙ cong (b k) (isProp≤ (≤-suc (pred-≤-pred hlt)) le)
    ... | inr p = subst (λ j → (h : j ≤ suc n) → a j h ≡ b j h) (sym p) endpoint le

Difference : (m n : ℕ) → Coefficients m n → Coefficients m n → Type
Difference m n a b = Σ[ p ∈ Profile m n ]
  (¬ (read-coefficient m n p a ≡ read-coefficient m n p b))

compare-coefficients : (m n : ℕ) (a b : Coefficients m n) → (a ≡ b) ⊎ Difference m n a b
compare-coefficients zero zero a b with a ≟ b
... | yes p = inl p
... | no ne = inr (tt , ne)
compare-coefficients zero (suc n) a b = inl (isPropUnit a b)
compare-coefficients (suc m) n a b with
  Bounded.search (Coefficients m) (Difference m) (compare-coefficients m) n a b
... | inl p = inl (funExt (λ k → funExt (p k)))
... | inr (k , le , q , ne) = inr ((k , le , q) , ne)

difference : (m n : ℕ) (a b : Coefficients m n) → ¬ (a ≡ b) → Difference m n a b
difference m n a b ne with compare-coefficients m n a b
... | inl p = Empty.rec (ne p)
... | inr q = q

coefficients-discrete : (m n : ℕ) → Discrete (Coefficients m n)
coefficients-discrete m n a b with compare-coefficients m n a b
... | inl p = yes p
... | inr (p , ne) = no (λ e → ne (cong (read-coefficient m n p) e))

coefficients-ext : (m n : ℕ) (a b : Coefficients m n)
  → ((p : Profile m n) → read-coefficient m n p a ≡ read-coefficient m n p b) → a ≡ b
coefficients-ext m n a b all with compare-coefficients m n a b
... | inl p = p
... | inr (p , ne) = Empty.rec (ne (all p))

-- The requested monomial witness is computable from nonvanishing of the
-- actual class on the testing space. No choice principle is needed.
witness-from-nonzero : (m r : ℕ) (xs : List (Adm r))
  → ¬ (columns m r Q.[ xs ] ≡ zeroH (m + r)) → CoefficientWitness m r xs
witness-from-nonzero m r xs ne = difference m (m + r)
  (matrix m r Q.[ xs ]) (matrix m r Q.[ [] ])
  (λ p → ne (isoFunInjective (chart m (m + r)) _ _ p))

NonzeroRows : (m r : ℕ) → Type
NonzeroRows m r = (x : Adm r) (xs : List (Adm r)) → Distinct r (x ∷ xs)
  → ¬ (columns m r Q.[ x ∷ xs ] ≡ zeroH (m + r))

rows-from-nonzero : (m r : ℕ) → NonzeroRows m r → RowSeparation m r
rows-from-nonzero m r nonzero x xs distinct =
  witness-from-nonzero m r (x ∷ xs) (nonzero x xs distinct)
