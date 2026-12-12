{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalPrimitiveDiagonal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using (Fin; fzero; fone)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Susp.Base using (Susp)
open import Cubical.Algebra.AbGroup.Base using (AbGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using (HⁿRP∞≅ℤ/2)
open import Sphere.WhiteheadSquareStability using (suspensionEquiv)
open import LW.CohBase using (H; pullH)
import Hopf.StableRecognitionStep as Step
open import Hopf.StableRecognitionUnit using (identity-nonzero)
open import Hopf.BoundedKunnethEvaluation using (K)

private
  up : (n : ℕ) → AbGroupEquiv (E.coHomGr (suc (suc n)) ℤ/2 (EM ℤ/2 (suc (suc n))))
    (E.coHomGr (suc n) ℤ/2 (EM ℤ/2 (suc n)))
  up n = compGroupEquiv pull-comparison (invGroupEquiv (suspensionEquiv n (K (suc n))))
    where
    pull-comparison : AbGroupEquiv (E.coHomGr (suc (suc n)) ℤ/2 (EM ℤ/2 (suc (suc n))))
      (E.coHomGr (suc (suc n)) ℤ/2 (Susp (EM ℤ/2 (suc n))))
    pull-comparison = (pullH (suc (suc n)) (Step.Comparison.cmp (suc n))
        , subst (λ d → isEquiv (pullH d (Step.Comparison.cmp (suc n))))
            (cong suc (+-zero (suc n))) (Step.Comparison.reflect (suc n) 0 zero-<suc))
      , E.coHomHom (suc (suc n)) (Step.Comparison.cmp (suc n)) .snd

  code : (n : ℕ) → AbGroupEquiv (E.coHomGr (suc n) ℤ/2 (EM ℤ/2 (suc n))) ℤ/2
  code zero = GroupIso→GroupEquiv (HⁿRP∞≅ℤ/2 1)
  code (suc n) = compGroupEquiv (up n) (code n)

  loop-prop : (n : ℕ) → isProp (EM ℤ/2 (suc (suc n))) → isProp (EM ℤ/2 (suc n))
  loop-prop n prop x y = isoFunInjective (Iso-EM-ΩEM+1 {G = ℤ/2} (suc n)) x y
    (isProp→isSet prop _ _ _ _)
  descend : (n : ℕ) → isProp (EM ℤ/2 (suc n)) → isProp (EM ℤ/2 1)
  descend zero p = p
  descend (suc n) p = descend n (loop-prop n p)

module At (n : ℕ) where
  m : ℕ
  m = suc n
  ι : H m (EM ℤ/2 m)
  ι = ST.∣ (λ x → x) ∣₂
  private
    decode : Fin 2 → H m (EM ℤ/2 m)
    decode = invEq (code n .fst)
    decode-zero : decode fzero ≡ E.0ₕ m
    decode-zero = IsGroupHom.pres1 (invGroupEquiv (code n) .snd)
    raw-rank : (x : H m (EM ℤ/2 m)) → (x ≡ E.0ₕ m) ⊎ (x ≡ decode fone)
    raw-rank x = choose (split (code n .fst .fst x))
      where
      split : (c : Fin 2) → (decode c ≡ E.0ₕ m) ⊎ (decode c ≡ decode fone)
      split = ℤ/2-elim (inl decode-zero) (inr refl)
      choose : (decode (code n .fst .fst x) ≡ E.0ₕ m) ⊎ (decode (code n .fst .fst x) ≡ decode fone)
        → (x ≡ E.0ₕ m) ⊎ (x ≡ decode fone)
      choose (inl p) = inl (sym (retEq (code n .fst) x) ∙ p)
      choose (inr p) = inr (sym (retEq (code n .fst) x) ∙ p)

  opaque
    nonzero : ¬ ι ≡ E.0ₕ m
    nonzero equality = PT.rec Empty.isProp⊥ impossible (Iso.fun ST.PathIdTrunc₀Iso equality)
      where
      impossible : ¬ ((λ (x : EM ℤ/2 m) → x) ≡ (λ _ → 0ₖ m))
      impossible p = identity-nonzero (cong ST.∣_∣₂ (funExt λ x → descend n prop x (0ₖ 1)))
        where
        prop : isProp (EM ℤ/2 m)
        prop x y = funExt⁻ p x ∙ sym (funExt⁻ p y)

    rank : (x : H m (EM ℤ/2 m)) → (x ≡ E.0ₕ m) ⊎ (x ≡ ι)
    rank x = choose (raw-rank x)
      where
      identifies : (ι ≡ E.0ₕ m) ⊎ (ι ≡ decode fone) → ι ≡ decode fone
      identifies (inl p) = Empty.rec (nonzero p)
      identifies (inr p) = p
      identifies-ι : ι ≡ decode fone
      identifies-ι = identifies (raw-rank ι)
      choose : (x ≡ E.0ₕ m) ⊎ (x ≡ decode fone) → (x ≡ E.0ₕ m) ⊎ (x ≡ ι)
      choose (inl p) = inl p
      choose (inr p) = inr (p ∙ sym identifies-ι)
