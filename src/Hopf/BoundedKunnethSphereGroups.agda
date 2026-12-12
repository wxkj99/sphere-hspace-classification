{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethSphereGroups where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Unit using (isContrUnit*)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Algebra.AbGroup.Base using (AbGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sᵐ,G]Full; Hⁿ[Sⁿ,G]≅G)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Hopf.BoundedKunnethEvaluation using (K; fund; fund-unit)

boolean-field : Iso Bool (ℤ/2 .fst)
boolean-field .Iso.fun false = fzero
boolean-field .Iso.fun true = fone
boolean-field .Iso.inv = ℤ/2-elim false true
boolean-field .Iso.sec = ℤ/2-elim refl refl
boolean-field .Iso.ret false = refl
boolean-field .Iso.ret true = refl

-- The diagonal sphere coordinate uses the normalized generator itself.
generator : (k : ℕ) → Bool → π' (suc k) (K (suc k))
generator k false = 1π' (suc k)
generator k true = ST.∣ fund (suc k) ∣₂

generator-at : (n : ℕ) → Bool → π' n (K n)
generator-at n false = 1π' n
generator-at n true = ST.∣ fund n ∣₂

module Diagonal (k : ℕ) where
  private
    value : AbGroupEquiv (E.coHomRedGr (suc k) ℤ/2 (S₊∙ (suc k))) ℤ/2
    value = compGroupEquiv (invGroupEquiv (E.coHom≅coHomRed k ℤ/2 (S₊∙ (suc k))))
      (Hⁿ[Sⁿ,G]≅G ℤ/2 k)
    normalization : (b : Bool) → value .fst .fst (generator k b) ≡ Iso.fun boolean-field b
    normalization false = IsGroupHom.pres1 (value .snd)
    normalization true = fund-unit (suc k)

  opaque
    equivalent : isEquiv (generator k)
    equivalent = subst isEquiv (funExt λ b →
      cong (invEq (value .fst)) (sym (normalization b)) ∙ retEq (value .fst) (generator k b))
      (compEquiv (isoToEquiv boolean-field) (invEquiv (value .fst)) .snd)

opaque
  off-diagonal : (k n : ℕ) → 1 ≤ n → ¬ (n ≡ suc k) → isContr (π' (suc k) (K n))
  off-diagonal k zero positive different = Empty.rec (¬-<-zero positive)
  off-diagonal k (suc n) positive different = isOfHLevelRetractFromIso 0
    (invIso (equivToIso (E.coHom≅coHomRed n ℤ/2 (S₊∙ (suc k)) .fst)))
    (isOfHLevelRetractFromIso 0
      (equivToIso (Hⁿ[Sᵐ,G]Full ℤ/2 (suc n) k .snd (snotz , different) .fst)) isContrUnit*)

  off-diagonal-zero : (k n : ℕ) → 1 ≤ n → ¬ (n ≡ suc k)
    → (x : π' (suc k) (K n)) → x ≡ 1π' (suc k)
  off-diagonal-zero k n positive different x =
    sym (off-diagonal k n positive different .snd x)
      ∙ off-diagonal k n positive different .snd (1π' (suc k))

  diagonal-at : (n : ℕ) → 1 ≤ n → isEquiv (generator-at n)
  diagonal-at zero bad = Empty.rec (¬-<-zero bad)
  diagonal-at (suc n) positive = subst isEquiv
    (funExt λ { false → refl ; true → refl }) (Diagonal.equivalent n)

  off-diagonal-at : (k n : ℕ) → 1 ≤ k → 1 ≤ n → ¬ (n ≡ k) → isContr (π' k (K n))
  off-diagonal-at zero n bad np different = Empty.rec (¬-<-zero bad)
  off-diagonal-at (suc k) n kp np different = off-diagonal k n np different
