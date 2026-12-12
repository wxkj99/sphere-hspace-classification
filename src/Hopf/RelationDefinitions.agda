{-# OPTIONS --safe #-}
module Hopf.RelationDefinitions where

open import Hopf.Dimensions using (pow2)
open import Cubical.Foundations.Prelude hiding (J; empty)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +-assoc; +∸; inj-+m; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (Σ; _,_; _×_)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

-- The presentation and decomposable words are independent of Theorems A and B.
open import Hopf.AdemPresentation
open import Hopf.CycleModule

record J (k : ℕ) : Type where
  constructor pairJ
  field
    iOf jOf : ℕ
    i≤j : iOf ≤ jOf
    j≤k : jOf ≤ k
    gap : ¬ (jOf ≡ suc iOf)
open J public

pickJ : ∀ {ℓ} {X : Type ℓ} (k : ℕ) → X → (J k → X) → ∀ i j → i ≤ j → j ≤ k → X
pickJ k neutral f i j h p with discreteℕ j (suc i)
... | yes _ = neutral
... | no neq = f (pairJ i j h p neq)

foldJ : ∀ {ℓ} {X : Type ℓ} (k : ℕ) → X → (X → X → X) → (J k → X) → X
foldJ k neutral op f = fold≤ k op (λ j p → fold≤ j op (λ i h → pickJ k neutral f i j h p))

weight : ∀ {k} → J k → ℕ
weight t = cycleDegree (iOf t) (jOf t)

total : ℕ → ℕ
total k = suc (pow2 (suc k))

bDegree : (k : ℕ) → J k → ℕ
bDegree k t = total k ∸ weight t

private
  powMono : ∀ {m n} → m ≤ n → pow2 m ≤ pow2 n
  powMono {m} (d , p) = subst (λ n → pow2 m ≤ pow2 n) p (go d)
    where
    go : (d : ℕ) → pow2 m ≤ pow2 (d + m)
    go zero = ≤-refl
    go (suc d) = ≤-trans (go d) ≤SumLeft

balance : ∀ k t → bDegree k t + weight t ≡ total k
balance k t = ≤-∸-+-cancel (≤-suc (≤-+-≤ (powMono (≤-trans (i≤j t) (j≤k t))) (powMono (j≤k t))))

Coefficients : ℕ → Type
Coefficients k = (t : J k) → Op (bDegree k t)

-- Coordinate of a_t z_t in L_k. Extension by zero for l > jOf t,
-- or when the cycle cannot itself have an l-th coordinate in its degree.
scaled : ∀ {k} (Z : NormalizedFamily) (a : Coefficients k) (t : J k) → L k (total k)
scaled {k} Z a t l le d p with ≤Dec l (jOf t) | ≤Dec (pow2 l) (weight t)
... | yes h | yes (e , s) = subst Op grade (a t *A v l h e s)
  where
  v = cycles Z (iOf t) (jOf t) (i≤j t) (gap t) .fst
  grade : bDegree k t + e ≡ d
  grade = inj-+m {m = pow2 l} (sym (+-assoc (bDegree k t) e (pow2 l)) ∙
          cong (bDegree k t +_) s ∙ balance k t ∙ sym p)
... | _ | _ = zeroOp

relationSum : ∀ {k} (Z : NormalizedFamily) → Coefficients k → L k (total k)
relationSum {k} Z a l p d s = foldJ k zeroOp _+A_ (λ t → scaled Z a t l p d s)

zeroL : ∀ {j q} → L j q
zeroL l p d s = zeroOp

ModSquare : ∀ {n} → Op n → Op n → Type
ModSquare {n} x y = ∥ Σ (Products n) (λ ts → x +A y ≡ value ts) ∥₁

distinguished : (k : ℕ) → 3 ≤ k → J k
distinguished k h = pairJ 0 k zero-≤ ≤-refl (λ p → ¬-<-zero (pred-≤-pred (subst (3 ≤_) p h)))

distinguishedDegree : ∀ k h → bDegree k (distinguished k h) ≡ pow2 k
distinguishedDegree k h = +∸ (pow2 k) (pow2 k)

record BRelation (Z : NormalizedFamily) (k : ℕ) (h : 3 ≤ k) : Type where
  field
    coeff : Coefficients k
    vanishes : relationSum Z coeff ≡ zeroL {k} {total k}
    indecomposable : ModSquare (subst Op (distinguishedDegree k h) (coeff (distinguished k h))) (Sq (pow2 k))
open BRelation public

-- B is uniform in the normalized family, not merely the chosen z.
B : Type
B = (Z : NormalizedFamily) (k : ℕ) (h : 3 ≤ k) → BRelation Z k h

