{-# OPTIONS --lossy-unification #-}
module Hopf.DetectorCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import LW.CohBase using (H; SqH; cupH)
open import Hopf.CartanPower using (module Power)
open import Hopf.CartanCoefficientGrades using (module Gr)
open import Hopf.CartanCoefficientModel using (module Model)
open import Hopf.CriticalEvaluationCore using (P; y; yPow)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.DetectorSpace using (odd-zero)
open import Hopf.ZerothSquare using (sq-unit)
open import Hopf.SquareStability using (sqClass)
open import Hopf.SuspendedDetectorSquare using (native)
open import Hopf.SuspendedDetectorPolynomial using (EvenRow)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.AdemPresentation using (choose₂)
open import Hopf.GradedFamily using (map-path)

open import Hopf.DetectorCartanBase using (module G; module M; module R; d; unit; power; final)

private
  module Pow = Power P y unit (odd-zero 1 _)

-- Extract Sq^{2u} from the homogeneous total square. Working with the
-- graded pairs keeps this independent of the client's degree witness.
opaque
  even-row : EvenRow
  even-row t u le e = G.read-grade {n = d t + d u} {m = d (t + u)}
    {x = sqClass (d t) (d u) (yPow t)}
    {y = if choose₂ t u then yPow (t + u) else zeroH (d (t + u))} e
    (native (d t) (d u) bound (yPow t)
     ∙ map-path (G.tag (d u +' d t)) (map-path (SqH (d t) (d u) bound) (sym (power t))
        ∙ M.N.square (d t) (d u) bound (R.pow t) (R.row t) (Pow.total-power t))
     ∙ map-path (λ n → G.tag n (R.row t n)) (+'≡+ (d u) (d t) ∙ +-comm (d u) (d t) ∙ e)
     ∙ map-path (G.tag (d (t + u))) (final t u))
    where
    bound : d u ≤ d t
    bound = subst2 _≤_ (sym (double-as-sum u)) (sym (double-as-sum t)) (≤-+-≤ le le)
