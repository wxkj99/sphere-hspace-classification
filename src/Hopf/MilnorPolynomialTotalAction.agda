{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialTotalAction where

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

import Hopf.MilnorPolynomialTotalMonomial as Monomial
import Hopf.MilnorPolynomialLinearExt as LinearExt

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)

module At (N : ℕ) where
  open Monomial.At N public

  opaque
    right-law : (n r : ℕ) (p : P.P) (a : Op n) → P.evaluate n (action r p) a ≡ P.evaluate (n + r) p (a *A Sq r)
    right-law n r p a = LinearExt.At.on-span N
      (λ q → P.evaluate n (action r q) a)
      (λ q → P.evaluate (n + r) q (a *A Sq r))
      (cong (λ q → P.evaluate n q a) (action-zero r))
      (λ q s → cong (λ u → P.evaluate n u a) (action-add r q s)) (λ q s → refl) (λ rs → right-monomial n r rs a) p
