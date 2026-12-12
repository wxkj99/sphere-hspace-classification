{-# OPTIONS --safe --lossy-unification #-}
module LW.CohFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Empty as ⊥
open import Cubical.HITs.SetTruncation as ST
open import LW.Compat.DepFinVec
open import LW.Compat using (ΠIso ; ¬m<m)
open import LW.Steenrod.SumTemp2 using (projˣ ; lastˣ ; flipFinIso')

private
  variable
    ℓ ℓ' ℓ'' : Level

-- Only finite products are commuted with set truncation; no choice principle.
mapˣ : {A : ℕ → Type ℓ} {B : ℕ → Type ℓ'}
  → ((d : ℕ) → A d → B d) → (N : ℕ) → A ˣ N → B ˣ N
mapˣ f zero v = f zero v
mapˣ f (suc N) (v , a) = mapˣ f N v , f (suc N) a

mapˣIso : {A : ℕ → Type ℓ} {B : ℕ → Type ℓ'}
  → ((d : ℕ) → Iso (A d) (B d)) → (N : ℕ) → Iso (A ˣ N) (B ˣ N)
mapˣIso e zero = e zero
mapˣIso e (suc N) = prodIso (mapˣIso e N) (e (suc N))

funProdIso : {W : Type ℓ} {A : Type ℓ'} {B : Type ℓ''}
  → Iso (W → A × B) ((W → A) × (W → B))
Iso.fun funProdIso f = (λ w → fst (f w)) , (λ w → snd (f w))
Iso.inv funProdIso (f , g) w = f w , g w
Iso.sec funProdIso _ = refl
Iso.ret funProdIso _ = refl

funˣIso : (W : Type ℓ) (A : ℕ → Type ℓ') (N : ℕ)
  → Iso (W → A ˣ N) ((λ d → W → A d) ˣ N)
funˣIso W A zero = idIso
funˣIso W A (suc N) = compIso funProdIso (prodIso (funˣIso W A N) idIso)

truncˣIso : (A : ℕ → Type ℓ) (N : ℕ)
  → Iso ∥ A ˣ N ∥₂ ((λ d → ∥ A d ∥₂) ˣ N)
truncˣIso A zero = idIso
truncˣIso A (suc N) = compIso setTruncOfProdIso (prodIso (truncˣIso A N) idIso)

truncˣ-β : (A : ℕ → Type ℓ) (N : ℕ) (v : A ˣ N)
  → Iso.fun (truncˣIso A N) ∣ v ∣₂ ≡ mapˣ (λ _ → ∣_∣₂) N v
truncˣ-β A zero v = refl
truncˣ-β A (suc N) (v , a) = cong (_, ∣ a ∣₂) (truncˣ-β A N v)

Bounded : (N : ℕ) (A : ℕ → Type ℓ) → Type ℓ
Bounded N A = (d : ℕ) → d ≤ N → A d

module _ (A : ℕ → Pointed ℓ) (N : ℕ) where
  extend : Bounded N (fst ∘ A) → (d : ℕ) → fst (A d)
  extend f d with Dichotomyℕ d N
  ... | inl p = f d p
  ... | inr p = snd (A d)

  extend-β : (f : Bounded N (fst ∘ A)) (d : ℕ) (p : d ≤ N)
    → extend f d ≡ f d p
  extend-β f d p with Dichotomyℕ d N
  ... | inl q = cong (f d) (isProp≤ q p)
  ... | inr q = ⊥.rec (¬m<m (≤-trans q p))

  extend-tail : (f : Bounded N (fst ∘ A)) (k : ℕ)
    → extend f (suc k + N) ≡ snd (A (suc k + N))
  extend-tail f k with Dichotomyℕ (suc k + N) N
  ... | inl p = ⊥.rec (¬m<m (≤-trans (k , +-suc k N) p))
  ... | inr p = refl

  boundedSupportIso : Iso (ΠDepFinVec A N) (Bounded N (fst ∘ A))
  Iso.fun boundedSupportIso f d p = fst f d
  Iso.inv boundedSupportIso f = extend f , extend-tail f
  Iso.sec boundedSupportIso f = funExt λ d → funExt (extend-β f d)
  Iso.ret boundedSupportIso f = toPathΠDepFinVec A N
    (λ d p → extend-β (λ d _ → fst f d) d p)

-- Degree-indexed finite product, with explicit bound proofs.
boundedˣIso : (A : ℕ → Pointed ℓ) (N : ℕ)
  → Iso ((fst ∘ A) ˣ N) (Bounded N (fst ∘ A))
boundedˣIso A N = compIso (invIso (ΠDepFinVec≅× N A)) (boundedSupportIso A N)

opaque
  support-proj : (A : ℕ → Pointed ℓ) (N d : ℕ) (p : d ≤ N)
    (v : ΠDepFinVec A N)
    → projˣ (fst ∘ A) N d p (Iso.fun (ΠDepFinVec≅× N A) v) ≡ fst v d
  support-proj A zero d (zero , p) v = fromPathP (λ i → fst v (p (~ i)))
  support-proj A (suc N) d (zero , p) v = fromPathP (λ i → fst v (p (~ i)))
  support-proj A zero d (suc k , p) v = ⊥.rec (snotz p)
  support-proj A (suc N) d (suc k , p) v =
    support-proj A N d (k , cong predℕ p) (ΠDepFinVec↓ N A v)
    ∙ ΠDepFinVec↓₁≡ N A v d (k , cong predℕ p)

  boundedˣ-β : (A : ℕ → Pointed ℓ) (N : ℕ) (v : (fst ∘ A) ˣ N)
    (d : ℕ) (p : d ≤ N)
    → Iso.fun (boundedˣIso A N) v d p ≡ projˣ (fst ∘ A) N d p v
  boundedˣ-β A N v d p = sym (support-proj A N d p (Iso.inv (ΠDepFinVec≅× N A) v))
    ∙ cong (projˣ (fst ∘ A) N d p) (Iso.sec (ΠDepFinVec≅× N A) v)

-- Reindex by the RP exponent k = N-d. The inverse of ΠIso is
-- precomposition with flipFin', so the forward map below computes by lookup.
exponentIso : (A : ℕ → Type ℓ) (N : ℕ)
  → Iso (Bounded N A) ((k : ℕ) → k ≤ N → A (N ∸ k))
exponentIso A N = compIso uncurryDegree
  (compIso (invIso (ΠIso {B = λ kp → A (N ∸ fst kp)}
    {B' = λ dp → A (fst dp)} (flipFinIso' N) (λ _ → idIso))) curryExponent)
  where
  uncurryDegree : Iso (Bounded N A) ((dp : Σ[ d ∈ ℕ ] d ≤ N) → A (fst dp))
  Iso.fun uncurryDegree f dp = f (fst dp) (snd dp)
  Iso.inv uncurryDegree f d p = f (d , p)
  Iso.sec uncurryDegree _ = refl
  Iso.ret uncurryDegree _ = refl

  curryExponent : Iso ((kp : Σ[ k ∈ ℕ ] k ≤ N) → A (N ∸ fst kp))
    ((k : ℕ) → k ≤ N → A (N ∸ k))
  Iso.fun curryExponent f k p = f (k , p)
  Iso.inv curryExponent f kp = f (fst kp) (snd kp)
  Iso.sec curryExponent _ = refl
  Iso.ret curryExponent _ = refl

opaque
  last-mapˣ : {A : ℕ → Type ℓ} {B : ℕ → Type ℓ'}
    (f : (d : ℕ) → A d → B d) (N : ℕ) (v : A ˣ N)
    → lastˣ B N (mapˣ f N v) ≡ f N (lastˣ A N v)
  last-mapˣ f zero v = refl
  last-mapˣ f (suc N) v = refl

  proj-mapˣ : {A : ℕ → Type ℓ} {B : ℕ → Type ℓ'}
    (f : (d : ℕ) → A d → B d) (N d : ℕ) (p : d ≤ N) (v : A ˣ N)
    → projˣ B N d p (mapˣ f N v) ≡ f d (projˣ A N d p v)
  proj-mapˣ {A = A} {B = B} f N d (zero , p) v =
    cong (subst B (sym p)) (last-mapˣ f N v)
    ∙ substCommSlice A B f (sym p) (lastˣ A N v)
  proj-mapˣ f zero d (suc k , p) v = ⊥.rec (snotz p)
  proj-mapˣ f (suc N) d (suc k , p) (v , a) = proj-mapˣ f N d (k , cong predℕ p) v

  last-funˣ : (W : Type ℓ) (A : ℕ → Type ℓ') (N : ℕ) (f : W → A ˣ N)
    → lastˣ (λ d → W → A d) N (Iso.fun (funˣIso W A N) f) ≡ λ w → lastˣ A N (f w)
  last-funˣ W A zero f = refl
  last-funˣ W A (suc N) f = refl

  proj-funˣ : (W : Type ℓ) (A : ℕ → Type ℓ') (N d : ℕ) (p : d ≤ N) (f : W → A ˣ N)
    → projˣ (λ d → W → A d) N d p (Iso.fun (funˣIso W A N) f)
      ≡ λ w → projˣ A N d p (f w)
  proj-funˣ W A N d (zero , p) f =
    cong (subst (λ d → W → A d) (sym p)) (last-funˣ W A N f)
    ∙ funExt (λ w → cong (subst A (sym p)) (cong (λ w → lastˣ A N (f w)) (transportRefl w)))
  proj-funˣ W A zero d (suc k , p) f = ⊥.rec (snotz p)
  proj-funˣ W A (suc N) d (suc k , p) f = proj-funˣ W A N d (k , cong predℕ p) (λ w → fst (f w))
