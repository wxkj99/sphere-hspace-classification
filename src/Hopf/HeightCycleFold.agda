{-# OPTIONS --safe #-}
module Hopf.HeightCycleFold where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation using (fold≤)
open import Hopf.RelationDefinitions using (J; pairJ; iOf; jOf; i≤j; j≤k; gap; pickJ)

index-path : ∀ {k} (t u : J k) → iOf t ≡ iOf u → jOf t ≡ jOf u → t ≡ u
index-path {k} t u left right i = pairJ (left i) (right i) (below i) (bounded i) (separated i)
  where
  below : PathP (λ r → left r ≤ right r) (i≤j t) (i≤j u)
  below = isProp→PathP (λ r → isProp≤ {m = left r} {n = right r}) (i≤j t) (i≤j u)
  bounded : PathP (λ r → right r ≤ k) (j≤k t) (j≤k u)
  bounded = isProp→PathP (λ r → isProp≤ {m = right r} {n = k}) (j≤k t) (j≤k u)
  separated : PathP (λ r → ¬ (right r ≡ suc (left r))) (gap t) (gap u)
  separated = isProp→PathP (λ r → isPropΠ {A = right r ≡ suc (left r)} (λ _ → E.isProp⊥)) (gap t) (gap u)

fold-map : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'}
  (f : A → B) (addA : A → A → A) (addB : B → B → B)
  → (∀ x y → f (addA x y) ≡ addB (f x) (f y))
  → ∀ k (g : (r : ℕ) → r ≤ k → A)
  → f (fold≤ k addA g) ≡ fold≤ k addB (λ r p → f (g r p))
fold-map f addA addB law zero g = refl
fold-map f addA addB law (suc k) g = law _ _
  ∙ cong (λ x → addB x (f (g (suc k) ≤-refl)))
    (fold-map f addA addB law k (λ r p → g r (≤-suc p)))

fold-cong : ∀ {ℓ} {A : Type ℓ} (combine : A → A → A) k
  (f g : (r : ℕ) → r ≤ k → A) → (∀ r p → f r p ≡ g r p)
  → fold≤ k combine f ≡ fold≤ k combine g
fold-cong combine zero f g same = same 0 ≤-refl
fold-cong combine (suc k) f g same = cong₂ combine
  (fold-cong combine k (λ r p → f r (≤-suc p)) (λ r p → g r (≤-suc p))
    (λ r p → same r (≤-suc p))) (same (suc k) ≤-refl)

prefix-map : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
  zA zB (addA : A → A → A) (addB : B → B → B)
  → f zA ≡ zB → (∀ x y → f (addA x y) ≡ addB (f x) (f y))
  → ∀ k q (bound : q ≤ k) (g : J k → A)
  → f (fold≤ q addA (λ r p → fold≤ r addA (λ i u → pickJ k zA g i r u (≤-trans p bound))))
    ≡ fold≤ q addB (λ r p → fold≤ r addB (λ i u → pickJ k zB (λ t → f (g t)) i r u (≤-trans p bound)))
prefix-map f zA zB addA addB at-zero at-add k q bound g = fold-map f addA addB at-add q _
  ∙ fold-cong addB q _ _ (λ r p → fold-map f addA addB at-add r _
    ∙ fold-cong addB r _ _ (λ i u → at-pick i r u (≤-trans p bound)))
  where
  at-pick : ∀ i r u p → f (pickJ k zA g i r u p) ≡ pickJ k zB (λ t → f (g t)) i r u p
  at-pick i r u p with discreteℕ r (suc i)
  ... | yes _ = at-zero
  ... | no _ = refl

prefix-cong : ∀ {ℓ} {A : Type ℓ} k q (bound : q ≤ k) neutral (combine : A → A → A)
  (f g : J k → A) → (∀ t → f t ≡ g t)
  → fold≤ q combine (λ r p → fold≤ r combine (λ i u → pickJ k neutral f i r u (≤-trans p bound)))
    ≡ fold≤ q combine (λ r p → fold≤ r combine (λ i u → pickJ k neutral g i r u (≤-trans p bound)))
prefix-cong k q bound neutral combine f g same = fold-cong combine q _ _
  (λ r p → fold-cong combine r _ _ (λ i u → at-pick i r u (≤-trans p bound)))
  where
  at-pick : ∀ i r u p → pickJ k neutral f i r u p ≡ pickJ k neutral g i r u p
  at-pick i r u p with discreteℕ r (suc i)
  ... | yes _ = refl
  ... | no g₀ = same (pairJ i r u p g₀)

module WithUnit {ℓ} {A : Type ℓ} (neutral : A) (combine : A → A → A)
  (unitL : ∀ x → combine neutral x ≡ x) (unitR : ∀ x → combine x neutral ≡ x) where

  fold-zero : ∀ k (f : (r : ℕ) → r ≤ k → A)
    → (∀ r p → f r p ≡ neutral) → fold≤ k combine f ≡ neutral
  fold-zero zero f same = same 0 ≤-refl
  fold-zero (suc k) f same = cong₂ combine
    (fold-zero k (λ r p → f r (≤-suc p)) (λ r p → same r (≤-suc p)))
    (same (suc k) ≤-refl) ∙ unitL neutral

  fold-hit : ∀ k t (f : (r : ℕ) → r ≤ k → A) x → t ≤ k
    → (∀ r p → t ≡ r → f r p ≡ x)
    → (∀ r p → ¬ (t ≡ r) → f r p ≡ neutral)
    → fold≤ k combine f ≡ x
  fold-hit zero t f x small on off = on 0 ≤-refl (≤0→≡0 small)
  fold-hit (suc k) t f x small on off with discreteℕ t (suc k)
  ... | yes equal = cong₂ combine
    (fold-zero k (λ r p → f r (≤-suc p))
      (λ r p → off r (≤-suc p) (λ same → <-irrefl (subst (_≤ k) (sym same ∙ equal) p))))
    (on _ ≤-refl equal) ∙ unitL x
  ... | no apart = cong₂ combine
    (fold-hit k t (λ r p → f r (≤-suc p)) x (≤-suc-≢ small apart)
      (λ r p → on r (≤-suc p)) (λ r p → off r (≤-suc p)))
    (off _ ≤-refl apart) ∙ unitR x

  prefix-hit : ∀ k q (bound : q ≤ k) (gap : ¬ (q ≡ 1)) (f : J k → A) x
    → (∀ t → iOf t ≡ 0 → jOf t ≡ q → f t ≡ x)
    → (∀ t → jOf t ≤ q → ¬ ((iOf t ≡ 0) × (jOf t ≡ q)) → f t ≡ neutral)
    → fold≤ q combine (λ r p → fold≤ r combine
      (λ i u → pickJ k neutral f i r u (≤-trans p bound))) ≡ x
  prefix-hit k q bound gap f x on off = fold-hit q q _ x ≤-refl row-on row-off
    where
    row-on : ∀ r p → q ≡ r → fold≤ r combine
      (λ i u → pickJ k neutral f i r u (≤-trans p bound)) ≡ x
    row-on r p equal = fold-hit r 0 _ x zero-≤ cell-on cell-off
      where
      cell-on : ∀ i u → 0 ≡ i → pickJ k neutral f i r u (≤-trans p bound) ≡ x
      cell-on i u same with discreteℕ r (suc i)
      ... | yes bad = E.rec (gap (equal ∙ bad ∙ cong suc (sym same)))
      ... | no g = on (pairJ i r u (≤-trans p bound) g) (sym same) (sym equal)
      cell-off : ∀ i u → ¬ (0 ≡ i) → pickJ k neutral f i r u (≤-trans p bound) ≡ neutral
      cell-off i u apart with discreteℕ r (suc i)
      ... | yes _ = refl
      ... | no g = off (pairJ i r u (≤-trans p bound) g) p (λ e → apart (sym (fst e)))
    row-off : ∀ r p → ¬ (q ≡ r) → fold≤ r combine
      (λ i u → pickJ k neutral f i r u (≤-trans p bound)) ≡ neutral
    row-off r p apart = fold-zero r _ cell
      where
      cell : ∀ i u → pickJ k neutral f i r u (≤-trans p bound) ≡ neutral
      cell i u with discreteℕ r (suc i)
      ... | yes _ = refl
      ... | no g = off (pairJ i r u (≤-trans p bound) g) p (λ e → apart (sym (snd e)))
