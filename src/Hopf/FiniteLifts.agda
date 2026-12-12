module Hopf.FiniteLifts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as EMH
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
import Hopf.PrimaryFiber as S

private
  -- This is propositional truncation over a bounded product, not choice
  -- over all natural numbers. The predicate does not depend on a bound proof.
  finite : (j : ℕ) (P : ℕ → Type)
    → ((l : ℕ) → l ≤ j → PT.∥ P l ∥₁)
    → PT.∥ ((l : ℕ) → l ≤ j → P l) ∥₁
  finite zero P each = PT.map build (each 0 ≤-refl)
    where
    build : P 0 → (l : ℕ) → l ≤ 0 → P l
    build a zero bound = a
    build a (suc l) bound = Empty.rec (¬-<-zero bound)
  finite (suc j) P each = PT.rec PT.squash₁
    (λ a → PT.map (build a) (finite j (λ l → P (suc l)) (λ l h → each (suc l) (suc-≤-suc h))))
    (each 0 zero-≤)
    where
    build : P 0 → ((l : ℕ) → l ≤ j → P (suc l)) → (l : ℕ) → l ≤ suc j → P l
    build a tail zero bound = a
    build a tail (suc l) bound = tail l (pred-≤-pred bound)

finite-choice : (j : ℕ) (P : ℕ → Type)
  → ((l : ℕ) → l ≤ j → PT.∥ P l ∥₁)
  → PT.∥ ((l : ℕ) → l ≤ j → P l) ∥₁
finite-choice = finite

-- Exactness at the bottom of the simultaneous primary fiber on any Y
-- whose mod-two cohomology has the required gap. No choice of a global
-- representative for a class, or of an untruncated lift, is made.
primary-lift : (k m : ℕ) (Y : Type)
  → ((r : ℕ) → 0 < r → r < pow2 (suc k) → (a : S.H (m + r) Y)
     → a ≡ EMH.0ₕ (m + r) {G = ℤ/2})
  → (v : S.H m Y)
  → PT.∥ Σ[ g ∈ (Y → S.F k m) ] (S.pull m g (S.u k m) ≡ v) ∥₁
primary-lift k m Y gap = ST.elim (λ _ → isProp→isSet PT.squash₁) on-representatives
  where
  on-representatives : (f : Y → S.K m)
    → PT.∥ Σ[ g ∈ (Y → S.F k m) ] (S.pull m g (S.u k m) ≡ ST.∣ f ∣₂) ∥₁
  on-representatives f = PT.map assemble (finite k nulls merely-null)
    where
    composite : (l : ℕ) → Y → S.K (m + pow2 l)
    composite l y = S.s (pow2 l) m .fst (f y)

    nulls : ℕ → Type
    nulls l = composite l ≡ (λ _ → 0ₖ {G = ℤ/2} (m + pow2 l))

    merely-null : (l : ℕ) → l ≤ k → PT.∥ nulls l ∥₁
    merely-null l bound = Iso.fun ST.PathIdTrunc₀Iso
      (gap (pow2 l) (pow2-positive l) (≤-+-≤ (pow2-positive k) (pow2-mono bound))
        ST.∣ composite l ∣₂)

    assemble : ((l : ℕ) → l ≤ k → nulls l)
      → Σ[ g ∈ (Y → S.F k m) ] (S.pull m g (S.u k m) ≡ ST.∣ f ∣₂)
    assemble h = (λ y → f y , (λ i l b → h l b i y)) , refl
