{-# OPTIONS --lossy-unification #-}
module Hopf.PrimaryProductSquares where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import LW.CohBase using (H; cupH; pullH)
open import Hopf.GeometricAdemExpansion using (square)
open import Hopf.GeometricAdemExtension using (zeroH)
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.DetectorProduct using (product-degree)
import Hopf.AdemPresentation as Algebra
import Hopf.LowIdeal as Ideal
import Hopf.PrimaryFiber as S
import Hopf.ActionLaws as Action
import Hopf.SecondaryUniqueness as Uniqueness
import Hopf.LowValuesProductLift as Lift
import Hopf.CartanLowGap as Cartan
open import Hopf.SmashTwoBaseCohomology using (restriction-injective)

opaque
  cast-vanishes : {W : Type} {m n : ℕ} (path : m ≡ n) (r : ℕ) (x : H m W)
    → square m r x ≡ zeroH (m + r)
    → square n r (subst (λ d → H d W) path x) ≡ zeroH (n + r)
  cast-vanishes {W} {m} path r x vanishes = J
    (λ n p → square n r (subst (λ d → H d W) p x) ≡ zeroH (n + r))
    (cong (square m r) (transportRefl x) ∙ vanishes) path

module At (j : ℕ) where
  module L = Lift.At j
  open L using (a; b; h; X)
  Z = X × X

  opaque
    bottom : ∀ r → 0 < r → r < a → square a r (S.u j a) ≡ zeroH (a + r)
    bottom r positive short = PT.rec (ST.squash₂ _ _)
      (λ { (word , realizes) → cong (λ op → S.act a r op (S.u j a)) (sym realizes)
        ∙ Uniqueness.At.killTerm j a word })
      (Ideal.low-ideal j r positive (subst (r <_) (double-as-sum h) short) (Algebra.Sq r))

    pulled : {Y : Type} (f : Y → X) → ∀ r → 0 < r → r < a
      → square a r (S.pull a f (S.u j a)) ≡ zeroH (a + r)
    pulled f r positive short = Action.act-pull a r (Algebra.Sq r) f (S.u j a)
      ∙ cong (S.pull (a + r) f) (bottom r positive short)

  module Gap = Cartan.At Z a (S.pull a fst (S.u j a)) (S.pull a snd (S.u j a))
    (pulled fst) (pulled snd)

  opaque
    product : ∀ r → 0 < r → r < a
      → square b r L.Cup.product-class ≡ zeroH (b + r)
    product r positive short = cast-vanishes (product-degree h h) r
      (cupH a a (S.pull a fst (S.u j a)) (S.pull a snd (S.u j a)))
      (Gap.Degree.vanishes r positive short)

    dyadic : (l : ℕ) → l ≤ j
      → square b (pow2 l) L.Cup.product-class ≡ zeroH (b + pow2 l)
    dyadic l bound = product (pow2 l) (pow2-positive l)
      (≤<-trans (pow2-mono bound)
        (subst (h <_) (sym (double-as-sum h)) (≤-+-≤ (pow2-positive j) ≤-refl)))

    vanishing : L.Vanishing
    vanishing l bound = restriction-injective L.X∙ L.X∙ (b + pow2 l) _ _
      (sym (Action.act-pull b (pow2 l) (Algebra.Sq (pow2 l)) L.Cup.quotient L.Cup.class)
        ∙ cong (square b (pow2 l)) L.Cup.restriction ∙ dyadic l bound)
