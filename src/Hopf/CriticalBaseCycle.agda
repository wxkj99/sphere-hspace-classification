{-# OPTIONS --safe #-}
module Hopf.CriticalBaseCycle where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; predℕ; snotz)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.ExpansionCoordinates
open import Hopf.CriticalBaseAdem using (standard-relation)

private
  v₀ v₁ v₂ : L 2 5
  v₀ = singleton 0 4 (Sq 4)
  v₁ = singleton 1 3 (Sq 2 *A Sq 1)
  v₂ = singleton 2 1 (Sq 1)

vector : L 2 5
vector = plusCoords (plusCoords v₀ v₁) v₂

closed : boundary vector ≡ zeroOp
closed = boundary-plus {j = 2} {n = 5} (plusCoords v₀ v₁) v₂
  ∙ cong₂ _+A_ (boundary-plus {j = 2} {n = 5} v₀ v₁
    ∙ cong₂ _+A_ (boundary-singleton {j = 2} {n = 5} 0 4 (Sq 4) zero-≤ refl ∙ substRefl {B = Op} (Sq 4 *A Sq 1))
      (boundary-singleton {j = 2} {n = 5} 1 3 (Sq 2 *A Sq 1) ≤-sucℕ refl ∙ substRefl {B = Op} ((Sq 2 *A Sq 1) *A Sq 2)))
    (boundary-singleton {j = 2} {n = 5} 2 1 (Sq 1) ≤-refl refl ∙ substRefl {B = Op} (Sq 1 *A Sq 4))
  ∙ standard-relation

standard : Cycle 2 5
standard = vector , closed

standard-leading : vector 2 ≤-refl 1 refl ≡ Sq 1
standard-leading = cong₂ _+A_
    (cong₂ _+A_ (singleton-miss 0 4 (Sq 4) 2 ≤-refl 1 refl (λ p → snotz (sym p)))
      (singleton-miss 1 3 (Sq 2 *A Sq 1) 2 ≤-refl 1 refl (λ p → snotz (sym (cong predℕ p))))
      ∙ Q.eq/ _ _ (aUnit nul))
    (singleton-hit 2 1 (Sq 1) ≤-refl refl)
  ∙ Q.eq/ _ _ (aUnit (sq 1))
