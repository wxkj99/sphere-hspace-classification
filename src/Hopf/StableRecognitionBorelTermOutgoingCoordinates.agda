{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelTermOutgoingCoordinates where

-- A derivative term, first evaluated in its own quoted bidegree and
-- then moved to a model cell, has exactly the selected outgoing value
-- of that cell. Both source and target displayed degree paths remain.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionBorelTerms as Terms
import Hopf.StableRecognitionBorelTermDifferentialSums as Sums
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionGridOutgoingInto as Into
import Hopf.StableRecognitionGridPositiveCoordinates as Positive
import Hopf.StableRecognitionGridOutgoingDegreeCoordinates as Coordinates

module Over (R : Ring ℓ-zero) where
  private
    module G = Grid.FiniteGrid R
    module O = Into.Over R
    module P = Positive.Over R

  module At (Index : Type) (weight : Index → ℕ) (cap s : ℕ) (E : G.Grid)
    (evaluate : (t : Terms.On.Term Index weight)
      → Terms.On.p Index weight t + Terms.On.q Index weight t ≤ cap
      → fst (E (Terms.On.p Index weight t) (Terms.On.q Index weight t))) where
    private
      module S = Sums.Over.At R Index weight cap s E evaluate
      module T = S.T
      module C = Coordinates.Over.At R s E

    entry : (u v : T.Term) (bound : suc (T.p u + T.q u) ≤ cap) (up : S.D.Up u v)
      (p q : ℕ) (pp : T.p u ≡ p) (qq : T.q u ≡ q)
      (b : ℕ) (row : b + suc s ≡ q)
      (vp : T.p v ≡ p + suc (suc s)) (vq : T.q v ≡ b)
      (v-bound : T.p v + T.q v ≤ cap)
      → subst2 (λ p q → fst (G.outgoing s E p q)) pp qq (S.entry u bound v up)
        ≡ fst (LinearIso.backward (P.outgoing s E p q (b , row)))
          (subst2 (λ p q → fst (E p q)) vp vq (evaluate v v-bound))
    entry u v bound up p q pp qq b row vp vq v-bound =
      C.source (T.p u) (T.q u) p q (T.p v) (T.q v) pp qq up
        (vp , cong (_+ suc s) vq ∙ row) _
      ∙ C.target p q (T.p v) (T.q v) (p + suc (suc s)) b vp vq
        (vp , cong (_+ suc s) vq ∙ row) (refl , row) _
      ∙ O.same-column s E p q b row _
      ∙ cong (λ x → fst (LinearIso.backward (P.outgoing s E p q (b , row)))
          (subst2 (λ p q → fst (E p q)) vp vq x))
        (cong (evaluate v) (isProp≤ _ v-bound))
