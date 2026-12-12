{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelZeroCoefficients where

-- The q=0 coefficient identification is fixed by the constant unit,
-- independently of any finite-basis choices.  Insertion of the unique
-- degree-zero original monomial is this actual coefficient isomorphism.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Fin using () renaming (fzero to zero2; fone to one2)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup using (AbGroupHom; AbGroupIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupHom≡; compGroupHom; idGroupHom; invGroupIso;
   GroupIso→GroupEquiv; GroupIso→GroupHom)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.Groups.Connected as Connected
open import Hopf.StableRecognitionIndices using (Mon; degree; positive-degree; sortedProp)
open import Hopf.StableRecognition using (K; χ; classOf; monClass)
import Hopf.StableRecognitionBorelFiberInsertion as Fiber
import Hopf.StableRecognitionBorelCoefficientMaps as Coefficient
import Hopf.StableRecognitionFiniteCoefficientCoordinates as Change

module At (m : ℕ) (positive : 0 < m) where
  unit-monomial : Mon m 0
  unit-monomial = [] , tt , refl

  unique-monomial : (z : Mon m 0) → z ≡ unit-monomial
  unique-monomial ([] , sorted , grade) = Σ≡Prop
    (λ xs → isProp× (sortedProp xs) (isSetℕ _ _)) refl
  unique-monomial (x ∷ xs , sorted , grade) = Empty.rec
    (¬-<-zero (subst (0 <_) grade (<≤-trans positive (positive-degree x xs))))

  connected : isConnected 2 (K m)
  connected = isConnectedSubtr 2 (fst higher)
    (subst (λ n → isConnected n (K m)) (sym (snd higher)) (isConnectedEM m))
    where
    higher : 2 ≤ suc m
    higher = suc-≤-suc positive

  unit-iso : Iso (fst ℤ/2) (E.coHom 0 ℤ/2 (K m))
  Iso.fun unit-iso = Connected.G→H⁰ connected ℤ/2
  Iso.inv unit-iso = Connected.H⁰→G connected ℤ/2
  Iso.sec unit-iso = Connected.H⁰→G→H⁰ connected ℤ/2
  Iso.ret unit-iso = Connected.G→H⁰→G connected ℤ/2

  unit-group-iso : AbGroupIso ℤ/2 (E.coHomGr 0 ℤ/2 (K m))
  fst unit-group-iso = unit-iso
  snd unit-group-iso = makeIsGroupHom (λ _ _ → refl)

  unit-hom : AbGroupHom ℤ/2 (E.coHomGr 0 ℤ/2 (K m))
  unit-hom = GroupIso→GroupHom unit-group-iso

  counit-hom : AbGroupHom (E.coHomGr 0 ℤ/2 (K m)) ℤ/2
  counit-hom = GroupIso→GroupHom (invGroupIso unit-group-iso)

  unit-counit : compGroupHom unit-hom counit-hom ≡ idGroupHom
  unit-counit = GroupHom≡ (funExt (Iso.ret unit-iso))

  monomial-unit : (z : Mon m 0) → classOf z ≡ fst unit-hom one2
  monomial-unit z = cong classOf (unique-monomial z)
    ∙ substRefl {B = λ d → E.coHom d ℤ/2 (K m)} (monClass [])

  module Insertion (Q : ℕ) (bound : 0 ≤ Q) (recognized : isEquiv (χ m 0)) where
    module F = Fiber.At m positive Q 0 bound recognized

    injection-unit : (z : Mon m 0) → F.injection z ≡ unit-hom
    injection-unit z = GroupHom≡ (funExt (ℤ/2-elim at-zero at-one))
      where
      at-zero : fst (F.injection z) zero2 ≡ fst unit-hom zero2
      at-zero = IsGroupHom.pres1 (snd (F.injection z))
      at-one : fst (F.injection z) one2 ≡ fst unit-hom one2
      at-one = F.injection-one z ∙ monomial-unit z

  module Over (A : Type) (p : ℕ) where
    module C = Coefficient.At A p
    module N = Change.Change A p (E.coHomGr 0 ℤ/2 (K m)) ℤ/2
      (GroupIso→GroupEquiv (invGroupIso unit-group-iso))

    normalization : AbGroupIso (E.coHomGr p (E.coHomGr 0 ℤ/2 (K m)) A) (E.coHomGr p ℤ/2 A)
    normalization = N.changeGroupIso

    normalize : E.coHom p (E.coHomGr 0 ℤ/2 (K m)) A → E.coHom p ℤ/2 A
    normalize = Iso.fun (fst normalization)

    actual-normalization : ∀ x → normalize x ≡ C.map counit-hom x
    actual-normalization x = refl

    normalize-unit : (x : E.coHom p ℤ/2 A) → normalize (C.map unit-hom x) ≡ x
    normalize-unit x = sym (C.composition unit-hom counit-hom x)
      ∙ cong (λ f → C.map f x) unit-counit ∙ C.identity x
