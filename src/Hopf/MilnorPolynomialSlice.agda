{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSlice where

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

import Hopf.MilnorPolynomialTotalExpansion as Expansion

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)

module At (N : ℕ) where
  open Expansion.At N public

  pick : Bool → P.P → P.P
  pick false p = P.z
  pick true p = p
  pick-zero : ∀ b → pick b P.z ≡ P.z
  pick-zero false = refl
  pick-zero true = refl
  pick-add : ∀ b p q → pick b p P.⊞ pick b q ≡ pick b (p P.⊞ q)
  pick-add false p q = P.add-unit P.z
  pick-add true p q = refl

  slice : ℕ → T.P → P.P
  slice r = DS.DS-Rec-Set.f (V.Vec ℕ (suc N)) (λ _ → C) (λ _ → str) P.P P.setP P.z
    (λ { (k V.∷ rs) a → pick (equal r k) (DS.base rs a) }) P._⊞_ P.add-assoc P.add-unit P.add-comm
    (λ { (k V.∷ rs) → cong (pick (equal r k)) (DS.base-neutral rs) ∙ pick-zero (equal r k) })
    (λ { (k V.∷ rs) a b → pick-add (equal r k) (DS.base rs a) (DS.base rs b)
      ∙ cong (pick (equal r k)) (DS.base-add rs a b) })

  action : ℕ → P.P → P.P
  action r p = slice r (total p)

  opaque
    slice-zero : ∀ r → slice r (CommRingStr.0r (snd T.ring)) ≡ P.z
    slice-zero r = refl

    slice-add : ∀ r p q → slice r (CommRingStr._+_ (snd T.ring) p q) ≡ slice r p P.⊞ slice r q
    slice-add r p q = refl

    action-zero : ∀ r → action r P.z ≡ P.z
    action-zero r = cong (slice r) (IsCommRingHom.pres0 (snd totalHom)) ∙ slice-zero r

    action-add : ∀ r p q → action r (p P.⊞ q) ≡ action r p P.⊞ action r q
    action-add r p q = cong (slice r) (IsCommRingHom.pres+ (snd totalHom) p q)
      ∙ slice-add r (total p) (total q)

