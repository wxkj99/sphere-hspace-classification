{-# OPTIONS --safe --lossy-unification #-}
module LW.CohBase where

open import Topology
open import Cubical.Data.Sigma
open ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (⌣[,,]-syntax)
open import LW.Steenrod.Grading using (⌣ₖ₂)
open import LW.Steenrod.Base using (component; top-digit; norm; product-β)

private
  variable
    ℓ ℓ' : Level
    Z : Type ℓ

H : (n : ℕ) → Type ℓ → Type ℓ
H n Z = coHom n ℤ/2 Z

cupH : (n m : ℕ) → H n Z → H m Z → H (n +' m) Z
cupH n m = ⌣[,,]-syntax n m ℤ/2Ring

pullH : {Z : Type ℓ} {W : Type ℓ'} (n : ℕ) → (W → Z) → H n Z → H n W
pullH n f = ST.map (λ g w → g (f w))

componentH : ∀ n d → H n Z → H d Z
componentH n d = ST.map (λ f z → component n d (f z))

component-natural : ∀ {Z : Type ℓ} {W : Type ℓ'} n d (f : W → Z) (y : H n Z)
  → pullH d f (componentH n d y) ≡ componentH n d (pullH n f y)
component-natural n d f = ST.elim (λ _ → isSetPathImplicit) (λ _ → refl)

totalEM : (n : ℕ) → EM ℤ/2 1 → EM ℤ/2 n → EM ℤ/2 (n +' n)
totalEM n x y = norm x n (λ _ → y)

T : (n : ℕ) → H n Z → H (n +' n) (EM ℤ/2 1 × Z)
T n = ST.map (λ f xw → totalEM n (fst xw) (f (snd xw)))

opaque
  Sq-top : (n : ℕ) (y : EM ℤ/2 n) → component n (n +' n) y ≡ ⌣ₖ₂ {n} {n} y y
  Sq-top n y = top-digit (n +' n) (λ x → totalEM n x y) ∙ product-β n (λ _ → y)

SqH-top : (n : ℕ) (y : H n Z) → componentH n (n +' n) y ≡ cupH n n y y
SqH-top n = ST.elim (λ _ → isSetPathImplicit)
  (λ f → cong ∣_∣₂ (funExt (λ z → Sq-top n (f z))))
