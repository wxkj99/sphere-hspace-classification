{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalPrimitiveK2Rank where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using (Fin; fzero; fone)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Susp.Base using (Susp)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedRetractFromIso)
open import Cubical.Algebra.AbGroup.Base using (AbGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (Iso-EM-ΩEM+1; Iso-EM-ΩEM+1-gen; ΩEM+1→EM-gen; ΩEM+1→EM-gen-refl; isConnectedEM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using (HⁿRP∞≅ℤ/2)
open import Sphere.WhiteheadSquareStability using (suspensionEquiv)
open import LW.CohBase using (H; pullH)
import Hopf.StableRecognitionStep as Step
open import Hopf.StableRecognitionUnit using (identity-nonzero)
open import Hopf.BoundedKunnethEvaluation using (K)

ι2 : H 2 (EM ℤ/2 2)
ι2 = ST.∣ (λ x → x) ∣₂

private
  pull-comparison : AbGroupEquiv (E.coHomGr 2 ℤ/2 (EM ℤ/2 2))
    (E.coHomGr 2 ℤ/2 (Susp (EM ℤ/2 1)))
  pull-comparison = (pullH 2 (Step.Comparison.cmp 1) , Step.Comparison.reflect 1 0 ≤-refl)
    , E.coHomHom 2 (Step.Comparison.cmp 1) .snd
  code : AbGroupEquiv (E.coHomGr 2 ℤ/2 (EM ℤ/2 2)) ℤ/2
  code = compGroupEquiv pull-comparison
    (compGroupEquiv (invGroupEquiv (suspensionEquiv 0 (K 1))) (GroupIso→GroupEquiv (HⁿRP∞≅ℤ/2 1)))
  decode : Fin 2 → H 2 (EM ℤ/2 2)
  decode = invEq (code .fst)
  decode-zero : decode fzero ≡ E.0ₕ 2
  decode-zero = IsGroupHom.pres1 (invGroupEquiv code .snd)
  primitive-rank : (x : H 2 (EM ℤ/2 2)) → (x ≡ E.0ₕ 2) ⊎ (x ≡ decode fone)
  primitive-rank x = choose (split (code .fst .fst x))
    where
    split : (c : Fin 2) → (decode c ≡ E.0ₕ 2) ⊎ (decode c ≡ decode fone)
    split = ℤ/2-elim (inl decode-zero) (inr refl)
    choose : (decode (code .fst .fst x) ≡ E.0ₕ 2) ⊎ (decode (code .fst .fst x) ≡ decode fone)
      → (x ≡ E.0ₕ 2) ⊎ (x ≡ decode fone)
    choose (inl p) = inl (sym (retEq (code .fst) x) ∙ p)
    choose (inr p) = inr (sym (retEq (code .fst) x) ∙ p)

opaque
  nonzero : ¬ ι2 ≡ E.0ₕ 2
  nonzero equality = PT.rec Empty.isProp⊥ impossible (Iso.fun ST.PathIdTrunc₀Iso equality)
    where
    impossible : ¬ ((λ (x : EM ℤ/2 2) → x) ≡ (λ _ → 0ₖ 2))
    impossible p = identity-nonzero (cong ST.∣_∣₂ (funExt λ x → prop-one x (0ₖ 1)))
      where
      prop-two : isProp (EM ℤ/2 2)
      prop-two x y = funExt⁻ p x ∙ sym (funExt⁻ p y)
      prop-one : isProp (EM ℤ/2 1)
      prop-one x y = isoFunInjective (Iso-EM-ΩEM+1 {G = ℤ/2} 1) x y
        (isProp→isSet prop-two _ _ _ _)

  rank : (x : H 2 (EM ℤ/2 2)) → (x ≡ E.0ₕ 2) ⊎ (x ≡ ι2)
  rank x = choose (primitive-rank x)
    where
    identifies : (ι2 ≡ E.0ₕ 2) ⊎ (ι2 ≡ decode fone) → ι2 ≡ decode fone
    identifies (inl p) = Empty.rec (nonzero p)
    identifies (inr p) = p
    identifies-ι : ι2 ≡ decode fone
    identifies-ι = identifies (primitive-rank ι2)
    choose : (x ≡ E.0ₕ 2) ⊎ (x ≡ decode fone) → (x ≡ E.0ₕ 2) ⊎ (x ≡ ι2)
    choose (inl p) = inl p
    choose (inr p) = inr (p ∙ sym identifies-ι)

module Based (b : EM ℤ/2 3) where
  G : Pointed₀
  G = (b ≡ b) , refl
  L : Iso (EM ℤ/2 2) (typ G)
  L = Iso-EM-ΩEM+1-gen {G = ℤ/2} 2 b
  α : G →∙ K 2
  α = ΩEM+1→EM-gen 2 b , ΩEM+1→EM-gen-refl 2 b
  x : H 2 (typ G)
  x = ST.∣ α .fst ∣₂
  connected : isConnected 3 (typ G)
  connected = isConnectedRetractFromIso 3 (invIso L) (isConnectedEM 2)
  private
    e : H 2 (typ G) ≃ H 2 (EM ℤ/2 2)
    e = E.coHomEquiv 2 L .fst
    bottom-encode : e .fst x ≡ ι2
    bottom-encode = cong ST.∣_∣₂ (funExt (Iso.ret L))

  opaque
    bottom-rank : (z : H 2 (typ G)) → (z ≡ E.0ₕ 2) ⊎ (z ≡ x)
    bottom-rank z = choose (rank (e .fst z))
      where
      choose : (e .fst z ≡ E.0ₕ 2) ⊎ (e .fst z ≡ ι2) → (z ≡ E.0ₕ 2) ⊎ (z ≡ x)
      choose (inl p) = inl (isoFunInjective (equivToIso e) _ _ p)
      choose (inr p) = inr (isoFunInjective (equivToIso e) _ _ (p ∙ sym bottom-encode))
    bottom-nonzero : ¬ x ≡ E.0ₕ 2
    bottom-nonzero p = nonzero (sym bottom-encode ∙ cong (e .fst) p)
