{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemMaster where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.Compat using (EM₁-ℤ/2→RP∞')
open import LW.Steenrod.Base using (S ; ∑RP∞' ; ∑RP∞'const)
open import LW.Steenrod.MasterTheorem using (S-MasterTheorem ; ∑RP∞'Fubini)
open import LW.CohBase
open PlusBis

private
  variable
    ℓ : Level

swapRP : {W : Type ℓ} → EM ℤ/2 1 × (EM ℤ/2 1 × W) → EM ℤ/2 1 × (EM ℤ/2 1 × W)
swapRP (u , v , w) = v , u , w

open import LW.AdemMasterPointwise public

opaque
  T-iterate : (n : ℕ) {W : Type ℓ} (y : H n W)
    → T (n +' n) (T n y)
      ≡ pullH ((n +' n) +' (n +' n)) swapRP (T (n +' n) (T n y))
  T-iterate n {W = W} = ST.elim {A = W → EM ℤ/2 n}
    (λ _ → isSetPathImplicit) λ (f : W → EM ℤ/2 n) →
      cong ∣_∣₂ (funExt λ (uvw : EM ℤ/2 1 × (EM ℤ/2 1 × W)) →
        totalEM-iterate n (fst uvw) (fst (snd uvw)) (f (snd (snd uvw))))
