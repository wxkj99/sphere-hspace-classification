{-# OPTIONS --safe #-}
module Hopf.Triple.Degrees where

open import Basics
open import Cubical.Data.List.Base using (List)
open import Hopf.Dimensions using (pow2; double-as-sum)
open import Hopf.Adem.Binary using (scale)

data Label : Type where
  plain up : ℕ → Label

Cell = Label × Label
Row = Label × List Cell

part : Label → ℕ
part (plain i) = i
part (up i) = i

unit : Label → ℕ
unit (plain _) = 0
unit (up _) = 1

deg : ℕ → Label → ℕ
deg k x = unit x + scale (suc k) (part x)

height : ℕ → ℕ
height k = pow2 (3 + k)

dimension : ℕ → ℕ
dimension k = height k + height k

private
  distribute : ∀ a b → doubleℕ (a + b) ≡ doubleℕ a + doubleℕ b
  distribute zero b = refl
  distribute (suc a) b = cong (2 +_) (distribute a b)

  scaled : ∀ k a b → scale k (a + b) ≡ scale k a + scale k b
  scaled zero a b = refl
  scaled (suc k) a b = cong doubleℕ (scaled k a b) ∙ distribute (scale k a) (scale k b)

twice : ∀ {m n} → m ≤ n → doubleℕ m ≤ doubleℕ n
twice {m} {n} p = subst2 _≤_ (sym (double-as-sum m)) (sym (double-as-sum n)) (≤-+-≤ p p)

private
  strict : ∀ k x y → deg 0 x < deg 0 y → deg k x < deg k y
  strict zero x y p = p
  strict (suc k) x y p = pred-≤-pred
    (≤-trans (suc-≤-suc (suc-≤-suc (bound x .fst)))
      (≤-trans (twice (strict k x y p)) (bound y .snd)))
    where
    bound : ∀ z → (deg (suc k) z ≤ doubleℕ (deg k z)) × (doubleℕ (deg k z) ≤ suc (deg (suc k) z))
    bound (plain i) = ≤-refl , ≤-suc ≤-refl
    bound (up i) = ≤-suc ≤-refl , ≤-refl

  nil : ∀ k → scale (suc k) 0 ≡ 0
  nil zero = refl
  nil (suc k) = cong doubleℕ (nil k)

focus : ∀ k → deg k (plain 4) ≡ height k
focus zero = refl
focus (suc k) = cong doubleℕ (focus k) ∙ double-as-sum (height k)

one : ∀ k → deg k (up 0) ≡ 1
one k = cong suc (nil k)

private
  size-grade : ∀ k → scale (suc k) 8 ≡ dimension k
  size-grade k = scaled (suc k) 4 4 ∙ cong₂ _+_ (focus k) (focus k)

  swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap a b c d = sym (+-assoc a b (c + d)) ∙ cong (a +_)
    (+-assoc b c d ∙ cong (_+ d) (+-comm b c) ∙ sym (+-assoc c b d)) ∙ +-assoc a c (b + d)

  total : ∀ k x y z → part x + (part y + part z) ≡ 8 → unit x + (unit y + unit z) ≡ 1
    → deg k x + (deg k y + deg k z) ≡ suc (dimension k)
  total k x y z n u =
    cong (deg k x +_) (swap (unit y) (scale (suc k) (part y)) (unit z) (scale (suc k) (part z)))
    ∙ swap (unit x) (scale (suc k) (part x)) (unit y + unit z) (scale (suc k) (part y) + scale (suc k) (part z))
    ∙ cong₂ _+_ u (cong (scale (suc k) (part x) +_) (sym (scaled (suc k) (part y) (part z)))
      ∙ sym (scaled (suc k) (part x) (part y + part z)) ∙ cong (scale (suc k)) n ∙ size-grade k)

-- Only the middle index may vanish. Rotation interchanges which endpoint to test.
End = Cell → Label

Inside : Label → Type
Inside x = (0 < deg 0 x) × (deg 0 x < 16)

inside? : ∀ x → Dec (Inside x)
inside? x = Dec× (≤Dec 1 (deg 0 x)) (≤Dec (suc (deg 0 x)) 16)

interval : ∀ k x → Inside x → (0 < deg k x) × (deg k x < dimension k)
interval k x (low , hi) = subst (_< deg k x) (nil k) (strict k (plain 0) x low)
  , subst (deg k x <_) (size-grade k) (strict k x (plain 8) hi)

Shape : End → Label → Cell → Type
Shape f x p@(y , z) = Inside (f p) × (part x + (part y + part z) ≡ 8)
  × (unit x + (unit y + unit z) ≡ 1)

fits? : ∀ f x p → Dec (Shape f x p)
fits? f x p@(y , z) = Dec× (inside? (f p)) (Dec×
  (discreteℕ (part x + (part y + part z)) 8) (discreteℕ (unit x + (unit y + unit z)) 1))

balance : ∀ k {f x p} → Shape f x p
  → deg k x + (deg k (p .fst) + deg k (p .snd)) ≡ suc (dimension k)
balance k {x = x} {y , z} (_ , n , u) = total k x y z n u

Large : Label → Type
Large x = 2 ≤ deg 0 x

two : ∀ k x → Large x → 2 ≤ deg k x
two k x h = subst (_< deg k x) (one k) (strict k (up 0) x h)

Off : Label → Type
Off x = ¬ (deg 0 x ≡ 8)

off-height : ∀ k x → Off x → ¬ (deg k x ≡ height k)
off-height k x ne with splitℕ-≤ (deg 0 x) 8
... | inl p = λ e → <→≢ (strict k x (plain 4) (≤→< p ne)) (e ∙ sym (focus k))
... | inr p = λ e → <→≢ (strict k (plain 4) x p) (focus k ∙ sym e)
