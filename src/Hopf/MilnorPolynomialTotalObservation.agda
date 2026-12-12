{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialTotalObservation where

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
import Hopf.StableRecognitionActualCoefficients as Actual

import Hopf.MilnorPolynomialSlice as Slicing

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)

module At (N : ℕ) where
  open Slicing.At N public

  read-pick : ∀ n b p a → P.evaluate n (pick b p) a ≡ b and P.evaluate n p a
  read-pick n false p a = refl
  read-pick n true p a = refl

  bounded-right : ∀ cs → Bounded N cs → (s : RightStep cs) → Bounded N (Right.profile s)
  bounded-right [] small doneR = small
  bounded-right (c ∷ cs) (small , rest) (keepR .c s) = small , bounded-right cs rest s
  bounded-right (suc c ∷ cs) (small , rest) (splitR .c s) = below , below , bounded-right cs rest s
    where below = ≤-trans (≤-sucℕ {c}) small

  read-term : (n r k : ℕ) (cs : List ℕ) → Bounded N cs → (a : Op n) → P.evaluate n (slice r (term k cs)) a
    ≡ equal r k and Actual.coefficient n cs a
  read-term n r k cs small a = read-pick n (equal r k) (Profiles.At.encoded N cs) a
    ∙ cong (equal r k and_) (Profiles.At.represents N n cs small a)

  read-sum : ∀ n r cs f a → P.evaluate n (slice r (sum cs f)) a
    ≡ sumRight cs (λ s → P.evaluate n (slice r (f s)) a)
  read-sum n r [] f a = refl
  read-sum n r (zero ∷ cs) f a = read-sum n r cs (λ s → f (keepR 0 s)) a
  read-sum n r (suc c ∷ cs) f a = cong₂ _⊕_
    (read-sum n r cs (λ s → f (keepR (suc c) s)) a)
    (read-sum n r cs (λ s → f (splitR c s)) a)

