{-# OPTIONS --safe --cubical #-}
module Sphere.MooreFinalTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; equivToIso)
open import Cubical.Foundations.Isomorphism using
  (isoFunInjective; isoToEquiv; invIso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
open import Sphere.Steenrod.Base using (SqRed; Sqₖ∙)

open PlusBis using (_+'_)

private
  variable
    A B : Pointed₀

opaque
  SqRed-precomp : (f : A →∙ B) (n i : ℕ)
    (x : coHomRed n ℤ/2 B)
    → coHomFun∙ (i +' n) f (SqRed i x)
      ≡ SqRed i (coHomFun∙ n f x)
  SqRed-precomp f n i = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ g → cong ST.∣_∣₂ (∘∙-assoc (Sqₖ∙ i) g f))

  coHomFun∙-injective-from-maps : (n : ℕ) (f : A →∙ B)
    → isEquiv (λ (g : B →∙ EM∙ ℤ/2 n) → g ∘∙ f)
    → (x y : coHomRed n ℤ/2 B)
    → coHomFun∙ n f x ≡ coHomFun∙ n f y → x ≡ y
  coHomFun∙-injective-from-maps n f isEq =
    isoFunInjective
      (ST.setTruncIso (equivToIso ((λ g → g ∘∙ f) , isEq)))

  SqRed-pullback-nonzero : (f : A →∙ B) (n i : ℕ)
    → isEquiv (λ (g : B →∙ EM∙ ℤ/2 (i +' n)) → g ∘∙ f)
    → (x : coHomRed n ℤ/2 B)
    → (SqRed i x ≡ 0ₕ∙ (i +' n) → ⊥)
    → SqRed i (coHomFun∙ n f x) ≡ 0ₕ∙ (i +' n) → ⊥
  SqRed-pullback-nonzero f n i isEq x nonzero zero =
    nonzero (coHomFun∙-injective-from-maps (i +' n) f isEq
      (SqRed i x) (0ₕ∙ (i +' n))
      (SqRed-precomp f n i x ∙ zero
        ∙ sym (IsGroupHom.pres1 (snd (coHomHom∙ (i +' n) f)))))

  SqRed-equiv-pullback-nonzero : (e : A ≃∙ B) (n i : ℕ)
    (x : coHomRed n ℤ/2 B)
    → (SqRed i x ≡ 0ₕ∙ (i +' n) → ⊥)
    → SqRed i (coHomFun∙ n (≃∙map e) x) ≡ 0ₕ∙ (i +' n) → ⊥
  SqRed-equiv-pullback-nonzero e n i =
    SqRed-pullback-nonzero (≃∙map e) n i
      (snd (isoToEquiv (invIso (post∘∙equiv e))))
