{-# OPTIONS --lossy-unification #-}
module Hopf.DetectorCartanBase where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import LW.CohBase using (H; SqH; cupH)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Hopf.CartanCoefficientGrades using (module Gr)
open import Hopf.CartanCoefficientModel using (module Model)
open import Hopf.CriticalEvaluationCore using (P; y; yPow)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.DetectorSpace using (odd-zero)
open import Hopf.ZerothSquare using (sq-unit)
open import Hopf.SquareStability using (sqClass)
open import Hopf.SuspendedDetectorSquare using (native)

open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.AdemPresentation using (choose₂)

module _ where
  module G = Gr P
  unit : SqH 2 0 zero-≤ y ≡ y
  unit = G.same (sym (native 2 0 zero-≤ y) ∙ G.cast (+-zero 2) (sqClass 2 0 y) ∙ cong (G.tag _) (sq-unit 2 y))
  one : H 0 P
  one = Cup.1ₕ {G'' = ℤ/2Ring}
  module M = Model P y one
  module R = M.R
  d = doubleℕ

  power : ∀ t → R.pow t ≡ yPow t
  power zero = refl
  power (suc t) = cong (M.Y (d t)) (power t) ∙ G.same (G.r2 (d t) y (yPow t) ∙ G.cast (+'≡+ 2 (d t)) (cupH 2 (d t) y (yPow t)))

  off : ∀ t u → R.off t u ≡ t + u
  off zero u = refl
  off (suc t) u = cong suc (off t u)

  select : ∀ t b → R.select (d t) b (R.pow t) ≡ (if b then yPow t else zeroH (d t))
  select t true = power t
  select t false = refl

  final : ∀ t u → R.row t (d (t + u)) ≡ (if choose₂ t u then yPow (t + u) else zeroH (d (t + u)))
  final t u = subst (λ a → R.row t (d a) ≡ R.select (d a) (choose₂ t u) (R.pow a))
    (off t u) (R.pascal t u) ∙ select (t + u) (choose₂ t u)

