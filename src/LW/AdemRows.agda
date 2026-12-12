{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool ; false ; true ; _⊕_)
open import Cubical.Data.Vec using (Vec ; [] ; _∷_ ; zipWith)
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (_+ₕ_ ; +ₕ-syntax ; 0ₕ ; rUnitₕ ; lUnitₕ ; assocₕ ; commₕ)
open import LW.CohBase

-- Pascal recursion computes binomial coefficients in the field with two elements.
choose₂ : ℕ → ℕ → Bool
choose₂ zero zero = true
choose₂ zero (suc k) = false
choose₂ (suc n) zero = true
choose₂ (suc n) (suc k) = choose₂ n k ⊕ choose₂ n (suc k)

-- Coefficient of X^a in X^offset (1+X)^n. In particular, negative
-- lower binomial indices give zero, rather than truncated subtraction.
shiftChoose₂ : (n offset a : ℕ) → Bool
shiftChoose₂ n zero a = choose₂ n a
shiftChoose₂ n (suc offset) zero = false
shiftChoose₂ n (suc offset) (suc a) = shiftChoose₂ n offset a

-- For i+j=5, the two binomial lower indices in the paper are
-- a-(1+2i) and a-(6-i), respectively. Unknowns are ordered by inner i.
row-entry : (a i : ℕ) → Bool
row-entry a i = shiftChoose₂ (6 ∸ i) (1 + 2 · i) a
  ⊕ shiftChoose₂ (6 ∸ i) (6 ∸ i) a

Row : Type
Row = Vec Bool 6

row : ℕ → Row
row a = row-entry a 0 ∷ row-entry a 1 ∷ row-entry a 2 ∷
        row-entry a 3 ∷ row-entry a 4 ∷ row-entry a 5 ∷ []

row-1-12 : row 1 ≡ (true ∷ false ∷ false ∷ false ∷ false ∷ true ∷ [])
row-1-12 = refl

row-2-11 : row 2 ≡ (false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ [])
row-2-11 = refl

row-3-10 : row 3 ≡ (true ∷ true ∷ false ∷ true ∷ false ∷ false ∷ [])
row-3-10 = refl

R2-rows : zipWith _⊕_ (row 1) (row 3)
  ≡ (false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ [])
R2-rows = refl

A5-rows : zipWith _⊕_ (row 2) (zipWith _⊕_ (row 1) (row 3))
  ≡ (false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ [])
A5-rows = refl

private
  variable
    ℓ : Level
    W : Type ℓ

opaque
  doubleH : (n : ℕ) (y : H n W) → (y +ₕ y) ≡ 0ₕ n
  doubleH n = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ w → +ₖ≡id-ℤ/2 n (f w))

  zero-sum-equal : (n : ℕ) (a b : H n W) → (a +ₕ b) ≡ 0ₕ n → a ≡ b
  zero-sum-equal n a b p =
    sym (rUnitₕ n a)
    ∙ cong (a +ₕ_) (sym (doubleH n b))
    ∙ assocₕ n a b b
    ∙ cong (_+ₕ b) p
    ∙ lUnitₕ n b

  -- The exact linear-algebra step is generic in the six coefficient classes.
  -- The third unknown does not occur in these three rows.
  combine-three-rows : (c₀ c₁ c₃ c₄ c₅ : H 11 W)
    → (c₀ +ₕ c₅) ≡ 0ₕ 11
    → (c₄ +ₕ c₅) ≡ 0ₕ 11
    → ((c₀ +ₕ c₁) +ₕ c₃) ≡ 0ₕ 11
    → ((c₄ +ₕ c₃) +ₕ c₁) ≡ 0ₕ 11
  combine-three-rows c₀ c₁ c₃ c₄ c₅ r₁ r₂ r₃ =
    cong (λ c → (c +ₕ c₃) +ₕ c₁)
      (zero-sum-equal 11 c₄ c₅ r₂ ∙ sym (zero-sum-equal 11 c₀ c₅ r₁))
    ∙ sym (assocₕ 11 c₀ c₃ c₁)
    ∙ cong (c₀ +ₕ_) (commₕ 11 c₃ c₁)
    ∙ assocₕ 11 c₀ c₁ c₃
    ∙ r₃

-- Target statement, with all six degree/bound witnesses explicit.
A5Statement : (W : Type ℓ) → Type ℓ
A5Statement W = (x : H 6 W) →
  ((SqH 10 1 (9 , refl) (SqH 6 4 (2 , refl) x)
    +[ 11 ]ₕ SqH 9 2 (7 , refl) (SqH 6 3 (3 , refl) x))
    +[ 11 ]ₕ SqH 7 4 (3 , refl) (SqH 6 1 (5 , refl) x)) ≡ 0ₕ 11
