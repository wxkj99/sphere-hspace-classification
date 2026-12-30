{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.PrimaryFiber where

open import Cohomology
open import Cohomology public using (K; H; ι; pull)
open import Hopf.Dimensions using (pow2; pow2-positive; positive-pred)
open import Hopf.Squares using (component∙)
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<; <→<ᵗ)

-- Fin (d−1) indexes Sq¹ through Sq^(d−1), where d = 2^(j+1).
count : ℕ → ℕ
count j = predℕ (pow2 (suc j))

Index : ℕ → Type
Index j = Fin (count j)

index-bound : ∀ j (i : Index j) → suc (fst i) < pow2 (suc j)
index-bound j (l , p) = subst (suc l <_) (positive-pred _ (pow2-positive (suc j)))
  (suc-≤-suc (<ᵗ→< {n = l} {m = count j} p))

locate : ∀ j l → suc l < pow2 (suc j) → Index j
locate j l p = l , <→<ᵗ {n = l} {m = count j}
  (pred-≤-pred (subst (suc l <_) (sym (positive-pred _ (pow2-positive (suc j)))) p))

B : ℕ → ℕ → Type
B j m = (i : Index j) → K (suc (fst i) + m)

shifted : ∀ m l → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 (suc l + m)
shifted m l = component∙ m (suc l + m)

axis-part : ∀ m l → EM∙ ℤ/2 (suc m) →∙ EM∙ ℤ/2 (suc l + m)
axis-part m zero = (λ x → x) , refl
axis-part m (suc l) = (λ _ → O (suc (suc l) + m)) , refl

include : ∀ j m → K (suc m) → B j m
include j m x (l , _) = fst (axis-part m l) x

b₀ : (j m : ℕ) → B j m
b₀ j m = include j m (O (suc m))

primary : (j m : ℕ) → K m → B j m
primary j m x (l , _) = fst (shifted m l) x

F : ℕ → ℕ → Type
F j m = Σ[ x ∈ K m ] (primary j m x ≡ b₀ j m)

primary₀ : (j m : ℕ) → primary j m (O m) ≡ b₀ j m
primary₀ j m i (l , _) = (snd (shifted m l) ∙ sym (snd (axis-part m l))) i

f₀ : (j m : ℕ) → F j m
f₀ j m = O m , primary₀ j m

p : (j m : ℕ) → F j m → K m
p j m = fst

u : (j m : ℕ) → H m (F j m)
u j m = pull m (p j m) (ι m)

ΩB : ℕ → ℕ → Type
ΩB j m = b₀ j m ≡ b₀ j m

ell : (j m : ℕ) → ΩB j m → F j m
ell j m γ = O m , primary₀ j m ∙ γ

restrict : (j m n : ℕ) → H n (F j m) → H n (ΩB j m)
restrict j m n = pull n (ell j m)

-- The only correction in the projective test is in the Sq¹ coordinate.
axis : ∀ j m → K m → ΩB j m
axis j m x = cong (include j m) (EM→ΩEM+1 m x)
