{-# OPTIONS --safe --lossy-unification #-}
module LW.StablePolynomial where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; 0ₕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.Compat.DepFinVec
open import LW.CohBase
open import LW.CohFinite
open import LW.CohKunneth
open import LW.CohCartan using (substH-β)
open import LW.Steenrod.SumTemp2 using (projˣ ; lastˣ ; sum ; sum-helper≤ ; ⌣ₖ₂' ; expEM₁)
open import LW.StablePolynomialPower public

private
  variable
    ℓ : Level
    W Z : Type ℓ

opaque
  pack-last : (N : ℕ) (g : (d : ℕ) → H d W)
    → lastˣ (λ d → H d W) N (pack {W = W} N g) ≡ g N
  pack-last zero g = refl
  pack-last (suc N) g = refl

  pack-proj : (N d : ℕ) (p : d ≤ N) (g : (r : ℕ) → H r W)
    → projˣ (λ r → H r W) N d p (pack {W = W} N g) ≡ g d
  pack-proj {W = W} N d (zero , p) g =
    cong (subst (λ r → H r W) (sym p)) (pack-last {W = W} N g)
    ∙ fromPathP (λ i → g (p (~ i)))
  pack-proj zero d (suc k , p) g = ⊥.rec (snotz p)
  pack-proj {W = W} (suc N) d (suc k , p) g =
    pack-proj {W = W} N d (k , cong predℕ p) g

  bounded-pack : (N : ℕ) (g : (r : ℕ) → H r W) (d : ℕ) (p : d ≤ N)
    → Iso.fun (boundedˣIso (λ r → H r W , 0ₕ r) N) (pack {W = W} N g) d p ≡ g d
  bounded-pack {W = W} N g d p =
    boundedˣ-β (λ r → H r W , 0ₕ r) N (pack {W = W} N g) d p
    ∙ pack-proj {W = W} N d p g

supportClasses : (N : ℕ) → (W → ΠDepFinVec (EM∙ ℤ/2) N) → Coeffsˣ N W
supportClasses {W = W} N c = classesˣ N
  (λ w → Iso.fun (ΠDepFinVec≅× N (EM∙ ℤ/2)) (c w))

supportFunction : (N : ℕ) → (W → ΠDepFinVec (EM∙ ℤ/2) N) → (d : ℕ) → H d W
supportFunction N c d = ∣ (λ w → fst (c w) d) ∣₂

opaque
  support-pack : (N : ℕ) (c : W → ΠDepFinVec (EM∙ ℤ/2) N)
    → supportClasses {W = W} N c ≡ pack {W = W} N (supportFunction {W = W} N c)
  support-pack {W = W} N c = isoFunInjective (boundedˣIso (λ d → H d W , 0ₕ d) N)
    (supportClasses {W = W} N c) (pack {W = W} N (supportFunction {W = W} N c))
    (funExt λ d → funExt λ p → classes-degree-β N c d p
      ∙ sym (bounded-pack {W = W} N (supportFunction {W = W} N c) d p))

  inverse-reindex : (N : ℕ) (c : W → ΠDepFinVec (EM∙ ℤ/2) N)
    → Iso.inv (Kunneth N W) (classes N c)
      ≡ Iso.inv (Kunnethˣ N W) (supportClasses {W = W} N c)
  inverse-reindex {W = W} N c =
    cong (Iso.inv (KunnethDegree N W))
      (Iso.ret (exponentIso (λ d → H d W) N)
        (Iso.fun (boundedˣIso (λ d → H d W , 0ₕ d) N) (supportClasses {W = W} N c)))
    ∙ cong (Iso.inv (Kunnethˣ N W))
        (Iso.ret (boundedˣIso (λ d → H d W , 0ₕ d) N) (supportClasses {W = W} N c))

  sum-classes-β : (N m : ℕ) (r : (d : ℕ) → d ≤ m → Z → EM ℤ/2 N)
    (k : ℕ) (p : k ≤ m)
    → sum-helper≤ m (λ d p → ∣ r d p ∣₂) (_+ₕ_ {n = N} {G = ℤ/2} {A = Z}) k p
      ≡ ∣ (λ z → sum-helper≤ m (λ d p → r d p z) (_+ₖ_ {G = ℤ/2} {n = N}) k p) ∣₂
  sum-classes-β N m r zero p = refl
  sum-classes-β {Z = Z} N m r (suc k) p =
    cong₂ (_+ₕ_ {n = N} {G = ℤ/2} {A = Z})
      (sum-classes-β {Z = Z} N m r k (≤-trans (1 , refl) p)) refl

  polynomial-rep-β : (N : ℕ) (h : (d : ℕ) → W → EM ℤ/2 d)
    → PolynomialClass.polynomial (λ d → ∣ h d ∣₂) N
      ≡ ∣ (λ xw → sum {A = EM ℤ/2} (_+ₖ_ {G = ℤ/2}) ⌣ₖ₂'
          (expEM₁ (fst xw)) (λ d → h d (snd xw)) N) ∣₂
  polynomial-rep-β {W = W} N h =
    finite-cong N (PolynomialClass.term (λ d → ∣ h d ∣₂) N)
      (λ d p → ∣ r d p ∣₂) (_+ₕ_ {n = N} {G = ℤ/2} {A = RP × W}) term-β N (0 , refl)
    ∙ sum-classes-β {Z = RP × W} N N r N (0 , refl)
    where
    r : (d : ℕ) → d ≤ N → RP × W → EM ℤ/2 N
    r d (k , p) xw = subst (EM ℤ/2) p
      (⌣ₖ₂' k d (expEM₁ (fst xw) k) (h d (snd xw)))
    term-β : (d : ℕ) (p : d ≤ N)
      → PolynomialClass.term (λ d → ∣ h d ∣₂) N d p ≡ ∣ r d p ∣₂
    term-β d (k , p) = substH-β (k + d) N p
      (λ (xw : RP × W) → ⌣ₖ₂' k d (expEM₁ (fst xw) k) (h d (snd xw)))

  support-eval-inverse : (N : ℕ) (c : W → ΠDepFinVec (EM∙ ℤ/2) N)
    → eval {W = W} N (supportClasses {W = W} N c)
      ≡ Iso.inv (Kunnethˣ N W) (supportClasses {W = W} N c)
  support-eval-inverse {W = W} N c =
    cong (eval {W = W} N) (support-pack {W = W} N c)
    ∙ PolynomialClass.horner-polynomial (supportFunction {W = W} N c) N
    ∙ polynomial-rep-β {W = W} N (λ d w → fst (c w) d)
    ∙ sym (Kunneth-inv-formula N c)
    ∙ inverse-reindex {W = W} N c

supportFor : (N : ℕ) → Reps N W → W → ΠDepFinVec (EM∙ ℤ/2) N
supportFor {W = W} N r w = Iso.inv (ΠDepFinVec≅× N (EM∙ ℤ/2))
  (Iso.inv (funˣIso W (EM ℤ/2) N) r w)

opaque
  support-realize : (N : ℕ) (r : Reps N W)
    → supportClasses {W = W} N (supportFor {W = W} N r) ≡ repClasses {W = W} N r
  support-realize {W = W} N r =
    cong (classesˣ N {W = W})
      (funExt λ w → Iso.sec (ΠDepFinVec≅× N (EM∙ ℤ/2))
        (Iso.inv (funˣIso W (EM ℤ/2) N) r w))
    ∙ cong (λ q → Iso.fun (truncˣIso (λ d → W → EM ℤ/2 d) N) ∣ q ∣₂)
        (Iso.sec (funˣIso W (EM ℤ/2) N) r)
    ∙ truncˣ-β (λ d → W → EM ℤ/2 d) N r

  -- The only reconstruction theorem used here: entirely class-level.
  -- Its essential step is checked Kunneth-inv-formula, not raw iso conversion.
  eval-inverse : (N : ℕ) (c : Coeffsˣ N W)
    → eval {W = W} N c ≡ Iso.inv (Kunnethˣ N W) c
  eval-inverse {W = W} N = elimCoeffs {W = W} N
    (λ c → eval {W = W} N c ≡ Iso.inv (Kunnethˣ N W) c)
    (λ _ → squash₂ _ _) λ r →
      cong (eval {W = W} N) (sym (support-realize {W = W} N r))
      ∙ support-eval-inverse {W = W} N (supportFor {W = W} N r)
      ∙ cong (Iso.inv (Kunnethˣ N W)) (support-realize {W = W} N r)

  eval-section : (N : ℕ) (h : H N (RP × W))
    → eval N (Iso.fun (Kunnethˣ N W) h) ≡ h
  eval-section N h = eval-inverse N (Iso.fun (Kunnethˣ N _) h) ∙ Iso.ret (Kunnethˣ N _) h

  coefficient-eval : (N d : ℕ) (p : d ≤ N) (c : Coeffsˣ N W)
    → coefficient N d p (eval N c) ≡ projˣ (λ d → H d W) N d p c
  coefficient-eval {W = W} N d p c =
    cong (coefficient N d p) (eval-inverse N c)
    ∙ cong (λ v → Iso.fun (boundedˣIso (λ d → H d W , 0ₕ d) N) v d p)
        (Iso.sec (Kunnethˣ N W) c)
    ∙ boundedˣ-β (λ d → H d W , 0ₕ d) N c d p
