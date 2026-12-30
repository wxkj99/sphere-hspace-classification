{-# OPTIONS --safe #-}
module Hopf.Adem.Diagonal where

open import Basics
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H)
open import Hopf.ModTwo using (module Linear)

module Sum {X : Type} (D : ℕ) where
  open Linear {X} D
  marker : ∀ i d → V → ℕ → V
  marker i d y j with discreteℕ (j + i) d
  ... | yes _ = y
  ... | no _ = z

  only : ∀ i d y n → (∀ j → j ≤ n → ¬ (j + i ≡ d)) → sum n (marker i d y) ≡ z
  only i d y n out = sum-path n (λ j h → off j (out j h)) ∙ sum-zero n
    where
    off : ∀ j → ¬ (j + i ≡ d) → marker i d y j ≡ z
    off j ne with discreteℕ (j + i) d
    ... | yes e = Empty.rec (ne e)
    ... | no _ = refl

  pick : ∀ i d y n → ((∀ j → j ≤ n → ¬ (j + i ≡ d)) → y ≡ z)
    → sum n (marker i d y) ≡ y
  pick i d y zero absent with discreteℕ i d
  ... | yes _ = refl
  ... | no ne = sym (absent (λ j h e → ne (sym (cong (_+ i) (≤0→≡0 h)) ∙ e)))
  pick i d y (suc n) absent with discreteℕ (suc n + i) d
  ... | yes e = cong (_⊞ y) (only i d y n (λ j h t →
      <-irrefl (subst (_≤ n) (inj-+m {m = i} (t ∙ sym e)) h)))
    ∙ E.lUnitₕ D y
  ... | no ne = cong (_⊞ z) (pick i d y n (λ h → absent (below h))) ∙ E.rUnitₕ D y
    where
    below : (∀ j → j ≤ n → ¬ (j + i ≡ d)) → ∀ j → j ≤ suc n → ¬ (j + i ≡ d)
    below h j le t with ≤-split le
    ... | inl low = h j (pred-≤-pred low) t
    ... | inr e = ne (sym (cong (_+ i) e) ∙ t)

  trim : ∀ h k (t : ℕ → V) → (∀ i → k < i → t i ≡ z) → sum (h + k) t ≡ sum k t
  trim zero k t van = refl
  trim (suc h) k t van = cong₂ _⊞_ (trim h k t van) (van (suc (h + k)) (suc-≤-suc (h , refl)))
    ∙ E.rUnitₕ D (sum k t)

  change : ∀ m d t → (∀ i → m < i → t i ≡ z) → (∀ i → d < i → t i ≡ z) → sum m t ≡ sum d t
  change m d t a b = sym (trim d m t a) ∙ cong (λ k → sum k t) (+-comm d m) ∙ trim m d t b
