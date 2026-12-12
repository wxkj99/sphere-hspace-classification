{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareCofibreNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import Sphere.WhiteheadSquareAxioms using (H)
open import Sphere.WhiteheadSquareCohomology

open PlusBis

boundary-representative : {A B : Type₀} (f : A → B) (n : ℕ)
  → (A → EM ℤ/2 n) → cofib f → EM ℤ/2 (suc n)
boundary-representative f n r (inl _) = 0ₖ (suc n)
boundary-representative f n r (inr _) = 0ₖ (suc n)
boundary-representative f n r (push a j) = EM→ΩEM+1 n (r a) j

opaque
  boundary-representative-β : {A B : Type₀} (f : A → B) (n : ℕ) (r : A → EM ℤ/2 n)
    → Cofibre.δ f n ST.∣ r ∣₂ ≡ ST.∣ boundary-representative f n r ∣₂
  boundary-representative-β f n r = cong ST.∣_∣₂
    (funExt λ { (inl _) → refl ; (inr _) → refl ; (push a j) → refl })

  cup-natural : {A B : Type₀} (n m : ℕ) (f : A → B) (x : H n B) (y : H m B)
    → coHomFun {G = ℤ/2} (n +' m) f (_⌣_ {G'' = ℤ/2Ring} {n = n} {m = m} x y)
      ≡ _⌣_ {G'' = ℤ/2Ring} {n = n} {m = m}
        (coHomFun {G = ℤ/2} n f x) (coHomFun {G = ℤ/2} m f y)
  cup-natural n m f = ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ _ _ → refl)

module CofibreMap {A B A' B' : Type₀}
  (f : A → B) (f' : A' → B') (a : A → A') (b : B → B')
  (commute : b ∘ f ≡ f' ∘ a) where

  map : cofib f → cofib f'
  map (inl _) = inl tt
  map (inr y) = inr (b y)
  map (push x j) = (push (a x) ∙ cong inr (sym (funExt⁻ commute x))) j

  opaque
    boundary-natural : (n : ℕ) (x : H n A')
      → coHomFun {G = ℤ/2} (suc n) map (Cofibre.δ f' n x)
        ≡ Cofibre.δ f n (coHomFun {G = ℤ/2} n a x)
    boundary-natural n = ST.elim (λ _ → ST.isSetPathImplicit) λ r →
      cong (coHomFun {G = ℤ/2} (suc n) map) (boundary-representative-β f' n r)
      ∙ cong ST.∣_∣₂ (funExt λ
        { (inl _) → refl
        ; (inr _) → refl
        ; (push x j) i → (cong-∙ (boundary-representative f' n r)
            (push (a x)) (cong inr (sym (funExt⁻ commute x)))
            ∙ sym (rUnit (EM→ΩEM+1 n (r (a x))))) i j })
      ∙ sym (boundary-representative-β f n (r ∘ a))
