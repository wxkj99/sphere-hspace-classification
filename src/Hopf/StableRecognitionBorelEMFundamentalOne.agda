{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelEMFundamentalOne where

-- The remaining N=1 case uses the library's geometric RP-infinity
-- calculation.  The identity's nonzero coordinate is proved directly
-- from Omega K_1 = F2; no named-operation generation is imported.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin using () renaming (fzero to zero2; fone to one2)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup using (AbGroupIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using (HⁿRP∞≅ℤ/2)

K₁ = EM ℤ/2 1

fundamental : E.coHom 1 ℤ/2 K₁
fundamental = ST.∣ (λ x → x) ∣₂

fundamental-nonzero : ¬ (fundamental ≡ E.0ₕ 1)
fundamental-nonzero equality = PT.rec Empty.isProp⊥ impossible
  (Iso.fun ST.PathIdTrunc₀Iso equality)
  where
  impossible : ¬ ((λ (x : K₁) → x) ≡ (λ _ → 0ₖ {G = ℤ/2} 1))
  impossible h = snotz (cong fst (isoFunInjective (Iso-EM-ΩEM+1 {G = ℤ/2} 0) one2 zero2
    (isProp→isSet prop _ _ _ _)))
    where
    prop : isProp K₁
    prop x y = funExt⁻ h x ∙ sym (funExt⁻ h y)

fundamental-group-iso : AbGroupIso (E.coHomGr 1 ℤ/2 K₁) ℤ/2
fundamental-group-iso = HⁿRP∞≅ℤ/2 1

private
  nonzero-is-one : (x : fst ℤ/2) → ¬ (x ≡ zero2) → x ≡ one2
  nonzero-is-one = ℤ/2-elim (λ impossible → Empty.rec (impossible refl)) (λ _ → refl)

fundamental-one : Iso.fun (fst fundamental-group-iso) fundamental ≡ one2
fundamental-one = nonzero-is-one (Iso.fun (fst fundamental-group-iso) fundamental)
  (λ equality → fundamental-nonzero (isoFunInjective (fst fundamental-group-iso) _ _
    (equality ∙ sym (IsGroupHom.pres1 (snd fundamental-group-iso)))))
