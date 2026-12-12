{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; true≢false; notIsEquiv)
open import Cubical.Data.Fin using (Iso-Bool-Fin2)
open import Cubical.Data.Nat using (ℕ; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using (cohomRP∞Iso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import LW.CohBase using (H)
open import Hopf.AdemPresentation hiding (value)
open import Hopf.StableRecognition using (ι; K)
open import Hopf.StableRecognitionIndices hiding (code)
open import Hopf.StableRecognitionStep using (module Stable)
open import Hopf.AdmissibleNormalization using (coverage)
open import Hopf.GeometricAdemExtension using (zeroH)
open import Hopf.ZerothSquare using (sq-unit)
import Hopf.RawCompatibility as RC

private
  -- Every nonconstant endomorphism of the two-element set is invertible.
  tab : Bool → Bool → Bool → Bool
  tab a b false = a
  tab a b true = b
  perm : ∀ a b → ¬ (b ≡ a) → isEquiv (tab a b)
  perm false false ne = Empty.rec (ne refl)
  perm true true ne = Empty.rec (ne refl)
  perm false true _ = subst isEquiv (funExt λ { false → refl ; true → refl }) (idIsEquiv Bool)
  perm true false _ = subst isEquiv (funExt λ { false → refl ; true → refl }) notIsEquiv

  nonconstant : ∀ (f : Bool → Bool) → ¬ (f true ≡ f false) → isEquiv f
  nonconstant f ne = subst isEquiv e (perm (f false) (f true) ne)
    where
    e : tab (f false) (f true) ≡ f
    e = funExt λ { false → refl ; true → refl }

  -- A null identity on RP∞ would contract its loop space, which is F₂.
  nonzero : ¬ (ι 1 ≡ zeroH 1)
  nonzero e = PT.rec Empty.isProp⊥ impossible (Iso.fun ST.PathIdTrunc₀Iso e)
    where
    loops = compIso Iso-Bool-Fin2 (Iso-EM-ΩEM+1 {G = ℤ/2} 0)
    impossible : ¬ ((λ (x : K 1) → x) ≡ (λ _ → 0ₖ {G = ℤ/2} 1))
    impossible p = true≢false (isoFunInjective loops true false
      (isProp→isSet prop _ _ _ _))
      where
      prop : isProp (K 1)
      prop x y = funExt⁻ p x ∙ sym (funExt⁻ p y)

  bit : Bool → Op 0
  bit false = zeroOp
  bit true = Sq 0

  only : (a : Adm 0) → evalAdm a ≡ Sq 0
  only ([] , _ , p) = cong Q.[_] (cong (λ t → subst Raw t (sq 0)) (isSetℕ 0 0 p refl)
    ∙ substRefl {B = Raw} (sq 0))
  only (i ∷ w , a , p) = Empty.rec (¬-<-zero (subst (0 <_) p (<≤-trans (head-positive i w a) ≤SumLeft)))

  sum-bit : (xs : List (Adm 0)) → Σ[ b ∈ Bool ] (bit b ≡ sumAdm xs)
  sum-bit [] = false , refl
  sum-bit (x ∷ xs) with sum-bit xs
  ... | false , p = true , sym (cong₂ _+A_ (only x) (sym p)
    ∙ Q.eq/ _ _ (aComm (sq 0) nul) ∙ Q.eq/ _ _ (aUnit (sq 0)))
  ... | true , p = false , sym (cong₂ _+A_ (only x) (sym p) ∙ Q.eq/ _ _ (char2 (sq 0)))

module UnitCase (adem : RC.GeometricAdem) where
  open Stable adem
  private
    value : Bool → H 1 (K 1)
    value b = ρ 1 0 (bit b)
    unit : value true ≡ ι 1
    unit = sym (transportRefl (value true))
      ∙ cong (λ p → subst (λ n → H n (K 1)) p (value true)) (isSetℕ _ _ refl (+-zero 1))
      ∙ sq-unit 1 (ι 1)
    code = compIso (cohomRP∞Iso 1) (invIso Iso-Bool-Fin2)
    detects : isEquiv value
    detects = lCancelIsEquiv (Iso.fun code) value
      (nonconstant (λ b → Iso.fun code (value b))
        (λ p → nonzero (sym unit ∙ isoFunInjective code _ _ p))) (isoToIsEquiv code)

    back : H 1 (K 1) → Op 0
    back y = bit (invEq (value , detects) y)
    left : ∀ a → back (ρ 1 0 a) ≡ a
    left a = PT.rec (Q.squash/ _ _) (λ { (xs , p) → result (sum-bit xs .fst) (sum-bit xs .snd ∙ p) }) (coverage a)
      where
      result : ∀ b → bit b ≡ a → back (ρ 1 0 a) ≡ a
      result b p = cong (λ t → back (ρ 1 0 t)) (sym p) ∙ cong bit (retEq (value , detects) b) ∙ p

  initial : isEquiv (ρ 1 0)
  initial = isoToIsEquiv (iso (ρ 1 0) back (secEq (value , detects)) left)

boolean-detects : (f : Bool → Bool) → ¬ (f true ≡ f false) → isEquiv f
boolean-detects = nonconstant

identity-nonzero : ¬ (ι 1 ≡ zeroH 1)
identity-nonzero = nonzero
