{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMNatural where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; +ₕ-syntax ; 0ₕ ; rUnitₕ)
open import LW.CohBase
open import LW.CohKunneth using (Coeffsˣ)
open import LW.CohCartan using (T-Cartan ; Cartan-degree)
open import LW.AdemAlgebra
open import LW.AdemHorner
open import LW.AdemFinite
open import LW.AdemParameters
open import LW.AdemExpansion
open import LW.AdemFinish
open PlusBis

private
  variable
    ℓ : Level

opaque
  T-natural : {W Z : Type ℓ} (n : ℕ) (f : Z → W) (y : H n W)
    → T n (pullH n f y)
      ≡ pullH (n +' n) (λ (z : RP × Z) → fst z , f (snd z)) (T n y)
  T-natural {W = W} n f = ST.elim {A = W → EM ℤ/2 n}
    (λ _ → isSetPathImplicit) λ (g : W → EM ℤ/2 n) → refl

opaque
  unitH : {W : Type ℓ} (n : ℕ) (a : H n W) → (a +[ n ]ₕ 0ₕ n) ≡ a
  unitH n a = rUnitₕ n a


opaque
  -- Keep the checked, but transparent, class Cartan proof generic before
  -- any concrete degree is supplied by the finite Adem calculation.
  CartanH : {Y : Type ℓ} (n m : ℕ) (y : H n Y) (z : H m Y)
    → T (n +' m) (cupH n m y z)
      ≡ subst (λ d → H d (RP × Y)) (Cartan-degree n m)
          (cupH (n +' n) (m +' m) (T n y) (T m z))
  CartanH n m y z = T-Cartan n m y z
