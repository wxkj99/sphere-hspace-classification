{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveCross where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ)
open Cubical.Data.Nat.PlusBis using (_+'_; +'-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; pullH; cupH)
open import LW.AdemAlgebra using (degree-loop)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.BoundedKunnethEvaluation using (fund)
open import Hopf.SmashCohomology using (restriction-injective)
import Hopf.SphereSmashCohomology as Sphere
import Hopf.CriticalEvaluationCore as S
import Hopf.DetectorSpace as Detector
open import Hopf.DetectorPowers using (powers-nonzero)

-- The two concrete cross terms used in the primitive calculation are
-- detected by the normalized sphere-cup equivalence, before any choice
-- of coordinates on the integral fiber is made.
module SphereRight (B : Pointed₀) (i q : ℕ) (positive : 1 ≤ q) where
  module C = Sphere.At B i
  opaque
    injective : (x y : H q (typ B)) → C.external q x ≡ C.external q y → x ≡ y
    injective x y path = isoFunInjective (C.cohomology q positive) x y
      (restriction-injective B (S₊∙ i) (i +' q) _ _
        (C.restriction q positive x ∙ path ∙ sym (C.restriction q positive y)))

    nonzero : (x : H q (typ B)) → ¬ (x ≡ zeroH q) → ¬ (C.external q x ≡ zeroH (i +' q))
    nonzero x nz path = nz (injective x (zeroH q)
      (path ∙ sym (Cup.⌣-0ₕ {G'' = ℤ/2Ring} i q (pullH i snd ST.∣ fund i .fst ∣₂))))

P∙ : Pointed₀
P∙ = S.P , S.baseP 0

first-detector : H 6 (S.P × S.K 4)
first-detector = cupH 2 4 (S.pull 2 fst S.y) (S.pull 4 snd (S.ι 4))

first-sample : S.P × S₊ 4 → S.P × S.K 4
first-sample (p , z) = p , fund 4 .fst z

opaque
  first-sample-value : S.pull 6 first-sample first-detector ≡ Sphere.At.external P∙ 4 2 S.y
  first-sample-value = Cup.comm⌣ℤ/2 2 4
    (S.pull 2 fst S.y) (S.pull 4 snd ST.∣ fund 4 .fst ∣₂)
    ∙ degree-loop (λ n → H n (S.P × S₊ 4)) 6 (+'-comm 4 2)
      (Sphere.At.external P∙ 4 2 S.y)

  first-nonzero : ¬ (first-detector ≡ zeroH 6)
  first-nonzero path = SphereRight.nonzero P∙ 4 2 (1 , refl) S.y Detector.y-nonzero
    (sym first-sample-value ∙ cong (S.pull 6 first-sample) path)

second-detector : H 6 (S₊ 2 × S.P)
second-detector = cupH 2 4 (S.pull 2 fst ST.∣ fund 2 .fst ∣₂) (S.pull 4 snd (S.yPow 2))

private
  swap : S.P × S₊ 2 → S₊ 2 × S.P
  swap (p , z) = z , p
  swap-external : (x : H 4 S.P)
    → S.pull 6 swap (cupH 2 4 (S.pull 2 fst ST.∣ fund 2 .fst ∣₂) (S.pull 4 snd x))
    ≡ Sphere.At.external P∙ 2 4 x
  swap-external = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

opaque
  second-nonzero : ¬ (second-detector ≡ zeroH 6)
  second-nonzero path = SphereRight.nonzero P∙ 2 4 (3 , refl) (S.yPow 2) (powers-nonzero 2)
    (sym (swap-external (S.yPow 2)) ∙ cong (S.pull 6 swap) path)
