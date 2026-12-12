{-# OPTIONS --safe --lossy-unification #-}
module LW.CohBase where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (⌣[,,]-syntax)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using (RP→EM-ℤ/2-CharacIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import LW.Compat using (EM₁-ℤ/2→RP∞' ; RP∞'∙)
open import LW.Steenrod.SumTemp2 using (projˣ ; lastˣ ; ⌣ₖ₂)
open import LW.Steenrod.Base using (Sq ; SqTot ; SqIneq ; S ; ∑RP∞'const ; SteenrodFunBool)
open PlusBis

private
  variable
    ℓ ℓ' : Level
    Z : Type ℓ

-- ℤ/2 here is the library's mod-two abelian group, not its carrier.
H : (n : ℕ) → Type ℓ → Type ℓ
H n Z = coHom n ℤ/2 Z

cupH : (n m : ℕ) → H n Z → H m Z → H (n +' m) Z
cupH n m = ⌣[,,]-syntax n m ℤ/2Ring

pullH : {Z : Type ℓ} {W : Type ℓ'} (n : ℕ) → (W → Z) → H n Z → H n W
pullH n f = ST.map (λ g w → g (f w))

SqH : (n i : ℕ) → i ≤ n → H n Z → H (i +' n) Z
SqH n i p = ST.map (λ f z → Sq n i p (f z))

SqH-natural : {Z : Type ℓ} {W : Type ℓ'} (n i : ℕ) (p : i ≤ n)
  (f : W → Z) (y : H n Z)
  → pullH (i +' n) f (SqH n i p y) ≡ SqH n i p (pullH n f y)
SqH-natural n i p f = ST.elim (λ _ → isSetPathImplicit) (λ _ → refl)

-- The total square before and after set truncation.
totalEM : (n : ℕ) → EM ℤ/2 1 → EM ℤ/2 n → EM ℤ/2 (n +' n)
totalEM n x y = subst (EM ℤ/2) (∑RP∞'const (EM₁-ℤ/2→RP∞' x) n)
  (S (EM₁-ℤ/2→RP∞' x) (λ _ → n) (λ _ → y))

T : (n : ℕ) → H n Z → H (n +' n) (EM ℤ/2 1 × Z)
T n = ST.map (λ f xw → totalEM n (fst xw) (f (snd xw)))

opaque
  -- projˣ indexes the degree of the coefficient, not the RP exponent.
  proj-last : ∀ {ℓ} (A : ℕ → Type ℓ) (N : ℕ) (p : N ≤ N) (v : A ˣ N)
    → projˣ A N N p v ≡ lastˣ A N v
  proj-last A N p v = cong (λ q → projˣ A N N q v) (isProp≤ p ≤-refl)
    ∙ transportRefl (lastˣ A N v)

  charac-last : (N : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 N)
    → lastˣ (EM ℤ/2) N (Iso.fun (RP→EM-ℤ/2-CharacIso N) f) ≡ f (0ₖ 1)
  charac-last zero f = refl
  charac-last (suc N) f = refl

  totalEM-base : (n : ℕ) (y : EM ℤ/2 n)
    → totalEM n (0ₖ 1) y ≡ ⌣ₖ₂ {n = n} {m = n} y y
  totalEM-base n y =
    cong (λ p → subst (EM ℤ/2) p (S (RP∞'∙ ℓ-zero) (λ _ → n) (λ _ → y)))
      (isSetℕ _ _ (∑RP∞'const (RP∞'∙ ℓ-zero) n) refl)
    ∙ transportRefl (S (RP∞'∙ ℓ-zero) (λ _ → n) (λ _ → y))
    ∙ SteenrodFunBool (λ _ → n) (λ _ → y)

  Sq-top : (n : ℕ) (y : EM ℤ/2 n)
    → Sq n n ≤-refl y ≡ ⌣ₖ₂ {n = n} {m = n} y y
  Sq-top n y = proj-last (EM ℤ/2) (n +' n) (SqIneq n n ≤-refl) (SqTot n y)
    ∙ charac-last (n +' n) (λ x → totalEM n x y)
    ∙ totalEM-base n y

SqH-top : (n : ℕ) (y : H n Z) → SqH n n ≤-refl y ≡ cupH n n y y
SqH-top n = ST.elim (λ _ → isSetPathImplicit)
  (λ f → cong ∣_∣₂ (funExt (λ z → Sq-top n (f z))))
