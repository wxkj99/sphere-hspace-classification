{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialTotalMonomial where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (≤-trans; ≤-sucℕ)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-assoc; +n-vec-lid)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_; _and_; if_then_else_; isSetBool)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.AdemPresentation using (Op; Sq; _*A_)
open import Hopf.MilnorDyadicTrajectories using (equal; Bounded)
import Hopf.MilnorRightProfiles as Right
open Right using (RightStep; doneR; keepR; splitR; count; sumRight; right-cong)
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialProfiles as Profiles
open Profiles using (atom; atom-zero; counting; profile-bounded)
import Hopf.MilnorPolynomialProfileEvaluation as Evaluation
import Hopf.MilnorActualRightAction as ActualRight
import Hopf.StableRecognitionActualCoefficients as Actual

import Hopf.MilnorPolynomialTotalObservation as Observation

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)

module At (N : ℕ) where
  open Observation.At N public

  opaque
    right-monomial : ∀ n r rs a → P.evaluate n (action r (P.monomial rs)) a
      ≡ P.evaluate (n + r) (P.monomial rs) (a *A Sq r)
    right-monomial n r rs a = cong (λ q → P.evaluate n (slice r q) a) (on-monomial rs)
      ∙ read-sum n r (P.profile rs) _ a
      ∙ right-cong (P.profile rs) _ _ (λ s → read-term n r (count s) (Right.profile s)
          (bounded-right (P.profile rs) (profile-bounded rs) s) a)
      ∙ sym (ActualRight.actual-right n r (P.profile rs) a)

