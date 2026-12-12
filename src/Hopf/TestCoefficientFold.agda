module Hopf.TestCoefficientFold where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.Nat.Order hiding (lt; eq)
open import Cubical.Relation.Nullary using (¬_; yes; no; isProp¬)
import Cubical.Data.Empty as Empty
import Hopf.Algebra as A

-- The entry (0,k) occurs exactly once in foldJ, despite the skipped cells
-- j=i+1 and the bound proofs threaded through both folds. No associativity
-- or commutativity needed, only the two unit laws.
module Collapse {ℓ} {X : Type ℓ} (z : X) (_⊕_ : X → X → X)
  (unitL : ∀ x → z ⊕ x ≡ x) (unitR : ∀ x → x ⊕ z ≡ x) where
  private
    all-zero : ∀ n (f : (i : ℕ) → i ≤ n → X) → (∀ i le → f i le ≡ z) → A.fold≤ n _⊕_ f ≡ z
    all-zero zero f van = van 0 ≤-refl
    all-zero (suc n) f van = cong₂ _⊕_ (all-zero n _ (λ i le → van i (≤-suc le))) (van (suc n) ≤-refl) ∙ unitL z

    first : ∀ n (f : (i : ℕ) → i ≤ n → X) → (∀ i le → 0 < i → f i le ≡ z)
      → A.fold≤ n _⊕_ f ≡ f 0 zero-≤
    first zero f van = cong (f 0) (isProp≤ _ _)
    first (suc n) f van = cong₂ _⊕_ (first n _ (λ i le → van i (≤-suc le))) (van (suc n) ≤-refl zero-<suc)
      ∙ unitR _ ∙ cong (f 0) (isProp≤ _ _)

    last-entry : ∀ n (f : (i : ℕ) → i ≤ n → X) → (∀ i le → i < n → f i le ≡ z)
      → A.fold≤ n _⊕_ f ≡ f n ≤-refl
    last-entry zero f van = refl
    last-entry (suc n) f van = cong (_⊕ f (suc n) ≤-refl) (all-zero n _ (λ i le → van i (≤-suc le) (suc-≤-suc le))) ∙ unitL _

  one-corner : ∀ k (high : 3 ≤ k) (f : A.J k → X)
    → ((t : A.J k) → A.jOf t < k → f t ≡ z)
    → ((t : A.J k) → A.jOf t ≡ k → 0 < A.iOf t → f t ≡ z)
    → A.foldJ k z _⊕_ f ≡ f (A.distinguished k high)
  one-corner k high f lower upper = last-entry k row zero-row ∙ first k (cells k ≤-refl) zero-col ∙ corner
    where
    cells : (j : ℕ) → j ≤ k → (i : ℕ) → i ≤ j → X
    cells j jk i ij = A.pickJ k z f i j ij jk
    row : (j : ℕ) → j ≤ k → X
    row j jk = A.fold≤ j _⊕_ (cells j jk)
    lower-cell : ∀ i j ij jk → j < k → cells j jk i ij ≡ z
    lower-cell i j ij jk lt with discreteℕ j (suc i)
    ... | yes _ = refl
    ... | no gap = lower (A.pairJ i j ij jk gap) lt
    zero-row : ∀ j jk → j < k → row j jk ≡ z
    zero-row j jk lt = all-zero j _ (λ i ij → lower-cell i j ij jk lt)
    zero-col : ∀ i ij → 0 < i → cells k ≤-refl i ij ≡ z
    zero-col i ij pos with discreteℕ k (suc i)
    ... | yes _ = refl
    ... | no gap = upper (A.pairJ i k ij ≤-refl gap) refl pos
    corner : cells k ≤-refl 0 zero-≤ ≡ f (A.distinguished k high)
    corner with discreteℕ k 1
    ... | yes eq = Empty.rec (A.gap (A.distinguished k high) eq)
    ... | no gap = cong (λ v → f (A.pairJ 0 k zero-≤ ≤-refl v)) (isProp¬ _ _ _)
