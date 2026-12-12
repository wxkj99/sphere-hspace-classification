{-# OPTIONS --safe --lossy-unification #-}

-- Small helpers present in the 2022 draft but not in cubical-0.9.
module Sphere.Steenrod.Compatibility where

open import Sphere.NatLemmas public using (+'-suc')

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.IntMod public using (ℤ/2)
open import Cubical.Algebra.Ring
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Empty as ⊥

open PlusBis

Kℤ/2 : ℕ → Type
Kℤ/2 = EM ℤ/2

Kℤ/2∙ : ℕ → Pointed₀
Kℤ/2∙ = EM∙ ℤ/2

ΩEM+1→EM∙ : {ℓ : Level} {G : AbGroup ℓ} (n : ℕ)
  → Ω (EM∙ G (suc n)) →∙ EM∙ G n
ΩEM+1→EM∙ n = ΩEM+1→EM n , ΩEM+1→EM-refl n

module EM-subst {ℓ : Level} (G : AbGroup ℓ) where
  substEM0ₖ : {x y : ℕ} (p : x ≡ y) → subst (EM G) p (0ₖ x) ≡ 0ₖ y
  substEM0ₖ {x = x} =
    J (λ y p → subst (EM G) p (0ₖ x) ≡ 0ₖ y) (transportRefl _)

  substEM0ₖ-refl : {x : ℕ} → substEM0ₖ {x = x} refl ≡ transportRefl (0ₖ x)
  substEM0ₖ-refl = transportRefl _

  substΩEM-refl : {x y : ℕ} (p : x ≡ y)
    → subst (λ x → fst (Ω (EM∙ G x))) p refl ≡ refl
  substΩEM-refl {x = x} =
    J (λ y p → subst (λ x → fst (Ω (EM∙ G x))) p refl ≡ refl)
      (transportRefl _)

  substEM : {n m : ℕ} (p : n ≡ m) → EM∙ G n →∙ EM∙ G m
  fst (substEM p) = subst (EM G) p
  snd (substEM p) = substEM0ₖ _

  substΩEM : {n m : ℕ} (p : n ≡ m) → Ω (EM∙ G n) →∙ Ω (EM∙ G m)
  fst (substΩEM p) = subst (fst ∘ Ω ∘ (EM∙ G)) p
  snd (substΩEM p) =
    J (λ m p → subst (fst ∘ Ω ∘ (EM∙ G)) p refl ≡ refl)
      (transportRefl refl) p

  substΩEM≡ : {n m : ℕ} (p : n ≡ m) → substΩEM p ≡ Ω→ (substEM p)
  substΩEM≡ {n = n} =
    J (λ m p → substΩEM p ≡ Ω→ (substEM p))
      (→∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt (λ p → transportRefl p
           ∙ (λ j i → hcomp (λ k → λ {(i = i0) → transportRefl (p i0) k
                                      ; (i = i1) → transportRefl (p i0) k
                                      ; (j = i0) → transportRefl (p i) k})
                             (transport refl (p i)))
           ∙ cong₂ (λ x y → sym x ∙∙ y ∙∙ x)
                   (sym substEM0ₖ-refl)
                   refl)))

substℕSwap : ∀ {ℓ} {B : ℕ → Type ℓ}
  → {n m : ℕ} (p q : n ≡ m)
  → (bn : B n)
  → subst B p bn ≡ subst B q bn
substℕSwap {B = B} p q bn i = subst B (isSetℕ _ _ p q i) bn

isPropTrichotomy : {n m : ℕ} → isProp (Trichotomy n m)
isPropTrichotomy (lt x) (lt y) = cong lt (isProp≤ x y)
isPropTrichotomy (lt x) (eq y) = ⊥.rec (<→≢ x y)
isPropTrichotomy (lt x) (gt y) = ⊥.rec (<-irrefl (<-trans x y))
isPropTrichotomy (eq x) (lt y) = ⊥.rec (<→≢ y x)
isPropTrichotomy (eq x) (eq y) = cong eq (isSetℕ _ _ _ _)
isPropTrichotomy (eq x) (gt y) = ⊥.rec (<→≢ y (sym x))
isPropTrichotomy (gt x) (lt y) = ⊥.rec (<-irrefl (<-trans x y))
isPropTrichotomy (gt x) (eq y) = ⊥.rec (<→≢ x (sym y))
isPropTrichotomy (gt x) (gt y) = cong gt (isProp≤ x y)

cong₂-⌣ₖ : ∀ {ℓ} (R : Ring ℓ)
  → (n : ℕ) (q : 0ₖ n ≡ 0ₖ n)
  → cong₂ (λ x y → x ⌣[ R R]ₖ y) q q ≡ refl
cong₂-⌣ₖ R n q =
    cong₂Funct (_⌣ₖ_ {G'' = R}) q q
  ∙ cong₂ _∙_ lem-l lem-r
  ∙ sym (rUnit refl)
  where
  lem-l : cong (λ x → x ⌣[ R R]ₖ 0ₖ n) q ≡ refl
  lem-l i j =
    hcomp (λ k → λ {(i = i0) → ⌣ₖ-0ₖ n n (q j) (~ k)
                   ; (i = i1) → ⌣ₖ-0ₖ n n (0ₖ n) (~ k)
                   ; (j = i0) → ⌣ₖ-0ₖ n n (q j) (~ k)
                   ; (j = i1) → ⌣ₖ-0ₖ n n (q j) (~ k)})
           (0ₖ (n +' n))

  lem-r : cong (λ x → 0ₖ n ⌣[ R R]ₖ x) q ≡ refl
  lem-r i j =
    hcomp (λ k → λ {(i = i0) → 0ₖ-⌣ₖ n n (q j) (~ k)
                   ; (i = i1) → 0ₖ-⌣ₖ n n (0ₖ n) (~ k)
                   ; (j = i0) → 0ₖ-⌣ₖ n n (q j) (~ k)
                   ; (j = i1) → 0ₖ-⌣ₖ n n (q j) (~ k)})
           (0ₖ (n +' n))

Ω→id : {ℓ : Level} {A : Pointed ℓ} → Ω→ (id∙ A) ≡ id∙ (Ω A)
Ω→id = →∙Homogeneous≡ (isHomogeneousPath _ _)
  (funExt λ p → sym (rUnit p))
