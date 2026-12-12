{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemMasterRaw where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.Compat using (RP∞')
open import LW.Steenrod.Base using (S ; ∑RP∞' ; ∑RP∞'const)
open import LW.Steenrod.MasterTheorem using (S-MasterTheorem ; ∑RP∞'Fubini)
open import LW.AdemTransport
open PlusBis

normalizedS : (X : RP∞' ℓ-zero) (n : ℕ) → EM ℤ/2 n → EM ℤ/2 (n +' n)
normalizedS X n y = subst (EM ℤ/2) (∑RP∞'const X n)
  (S X (λ _ → n) (λ _ → y))

opaque
  normalizedS-iterate : (X Y : RP∞' ℓ-zero) (n : ℕ) (y : EM ℤ/2 n)
    → normalizedS X (n +' n) (normalizedS Y n y)
      ≡ normalizedS Y (n +' n) (normalizedS X n y)
  normalizedS-iterate X Y n y = normalize-commute (EM ℤ/2)
    (λ a → ∑RP∞' X (λ _ → a)) (λ a → ∑RP∞' Y (λ _ → a))
    (λ a z → S X (λ _ → a) (λ _ → z)) (λ a z → S Y (λ _ → a) (λ _ → z))
    n (n +' n) ((n +' n) +' (n +' n))
    (∑RP∞'const X n) (∑RP∞'const Y n)
    (∑RP∞'const X (n +' n)) (∑RP∞'const Y (n +' n))
    (∑RP∞'Fubini X Y (λ _ _ → n)) y
    (S-MasterTheorem X Y (λ _ _ → n) (λ _ _ → y))
