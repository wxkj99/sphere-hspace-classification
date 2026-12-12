{-# OPTIONS --safe #-}
module Hopf.CriticalHeightCycle where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; snotz)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetQuotients as Q
open import Cubical.Relation.Nullary using (¬_)
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.Dimensions using (pow2)
open import Hopf.ExpansionCoordinates
open import Hopf.HeightInductionAdem using (module Height)
import Hopf.CriticalHeightRows as Rows
import Hopf.RelationGenerationCore as G

private
  cancel : ∀ {n} (a : Op n) → a +A a ≡ zeroOp
  cancel = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (char2 a))
  unit : ∀ {n} (a : Op n) → zeroOp +A a ≡ a
  unit = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (aUnit a))

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) where
  module R = Rows.At j large Z
  open Height j large using (h; c)
  h₂ = pow2 (suc j)
  q = suc h₂
  private
    v₀ vj vt low : L (suc j) q
    v₀ = singleton 0 h₂ (Sq h₂)
    vj = singleton j (suc h) c
    vt = singleton (suc j) 1 (Sq 1)
    low = plusCoords v₀ vj

  vector : L (suc j) q
  vector = plusCoords low vt

  closed : boundary vector ≡ zeroOp
  closed = boundary-plus low vt
    ∙ cong₂ _+A_ (boundary-plus v₀ vj
      ∙ cong₂ _+A_ (boundary-singleton {j = suc j} {n = q} 0 h₂ (Sq h₂) zero-≤ (+-comm h₂ 1))
          (boundary-singleton {j = suc j} {n = q} j (suc h) c ≤-sucℕ refl)
      ∙ R.row₀)
      (boundary-singleton {j = suc j} {n = q} (suc j) 1 (Sq 1) ≤-refl refl ∙ substRefl {B = Op} (Sq 1 *A Sq h₂))
    ∙ cancel (Sq 1 *A Sq h₂)

  leading-vector : vector (suc j) ≤-refl 1 refl ≡ Sq 1
  leading-vector = cong₂ _+A_
      (cong₂ _+A_ (singleton-miss 0 h₂ (Sq h₂) (suc j) ≤-refl 1 refl (λ p → snotz (sym p)))
        (singleton-miss j (suc h) c (suc j) ≤-refl 1 refl (λ p → <-irrefl (subst (j <_) (sym p) ≤-refl)))
        ∙ unit zeroOp)
      (singleton-hit (suc j) 1 (Sq 1) ≤-refl refl)
    ∙ unit (Sq 1)

  standard : Cycle (suc j) q
  standard = vector , closed

  private
    gap : ¬ (suc j ≡ 1)
    gap p = ¬-<-zero (pred-≤-pred (subst (3 ≤_) p (suc-≤-suc large)))
    chosen = cycles Z 0 (suc j) zero-≤ gap
    difference-vector = plusCoords vector (chosen .fst)
    difference-closed : boundary difference-vector ≡ zeroOp
    difference-closed = boundary-plus vector (chosen .fst) ∙ cong₂ _+A_ closed (chosen .snd) ∙ unit zeroOp
    leading-zero : difference-vector (suc j) ≤-refl 1 refl ≡ zeroOp
    leading-zero = cong₂ _+A_ leading-vector (leading Z 0 (suc j) zero-≤ gap) ∙ cancel (Sq 1)
    top-zero : G.TopZero difference-vector
    top-zero d p = subst (λ a → difference-vector (suc j) ≤-refl (fst a) (snd a) ≡ zeroOp)
      (isProp≤ (1 , refl) (d , p)) leading-zero

  -- The two normalized cycles differ by a closed row in the old module.
  -- This conclusion includes all degree transports in the top coordinate.
  difference : Cycle j q
  difference = G.restrict difference-vector , G.restrict-cycle difference-vector difference-closed top-zero

  difference-extends : G.extend ≤-sucℕ (difference .fst) ≡ difference-vector
  difference-extends = G.restore difference-vector top-zero

  normalization-gap : ¬ (suc j ≡ 1)
  normalization-gap = gap
