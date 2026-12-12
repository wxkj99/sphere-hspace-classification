{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelEMFundamental where

-- Non-circular first cohomology of K(F2,N), N>=2.  The actual coordinate
-- is evaluation on the sphere carrying coefficient 1.  Its kernel is
-- zero by the geometric EM pi-detection theorem, and the actual identity
-- cohomology class maps to 1.  No cohomology generation is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin using () renaming (fzero to zero2; fone to one2)
open import Cubical.Algebra.AbGroup using (AbGroupHom; AbGroupIso; AbGroupStr; AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤ/2-rec)
open import Cubical.Algebra.Group.Morphisms using (BijectionIso; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom; BijectionIso→GroupIso)
open import Cubical.Homotopy.Group.Base using (πGr; π'Gr; πHom; π'Gr≅πGr; 1π)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Sphere.EMEval as Eval
import Sphere.EMHom as Detect
import Hopf.StableRecognitionEMMapFaithfulness as ClassEvaluation

module At (n : ℕ) where
  degree : ℕ
  degree = 2 + n

  X : Pointed₀
  X = EM∙ ℤ/2 degree

  module Coordinate = ClassEvaluation.At ℤ/2 ℤ/2 n

  sphere-one : fst (π'Gr (suc n) X)
  sphere-one = invEq (fst (Eval.sphere-equiv ℤ/2 n)) one2

  evaluation : AbGroupHom (E.coHomGr degree ℤ/2 (typ X)) ℤ/2
  evaluation = ClassEvaluation.evaluation-in-class n X ℤ/2 sphere-one

  fundamental : E.coHom degree ℤ/2 (typ X)
  fundamental = ST.∣ (λ x → x) ∣₂

  fundamental-one : fst evaluation fundamental ≡ one2
  fundamental-one = identity-on-sphere sphere-one
    ∙ secEq (fst (Eval.sphere-equiv ℤ/2 n)) one2
    where
    identity-on-sphere : (a : fst (π'Gr (suc n) X))
      → Eval.ev n X ℤ/2 fundamental a ≡ fst (fst (Eval.sphere-equiv ℤ/2 n)) a
    identity-on-sphere = ST.elim (λ _ → isProp→isSet (AbGroupStr.is-set (snd ℤ/2) _ _)) (λ _ → refl)

  private
    module ForMap (f : X →∙ X) (vanishes : fst evaluation ST.∣ fst f ∣₂ ≡ zero2) where
      coefficient-hom : AbGroupHom ℤ/2 ℤ/2
      coefficient-hom = compGroupHom
        (GroupEquiv→GroupHom (invGroupEquiv (Eval.sphere-equiv ℤ/2 n)))
        (Eval.ev-hom n X ℤ/2 ST.∣ fst f ∣₂)

      coefficients-zero : (c : fst ℤ/2) → fst coefficient-hom c ≡ zero2
      coefficients-zero = ℤ/2-elim (IsGroupHom.pres1 (snd coefficient-hom)) vanishes

      all-spheres-zero : (a : fst (π'Gr (suc n) X)) → Eval.ev n X ℤ/2 ST.∣ fst f ∣₂ a ≡ zero2
      all-spheres-zero a = cong (Eval.ev n X ℤ/2 ST.∣ fst f ∣₂)
        (sym (retEq (fst (Eval.sphere-equiv ℤ/2 n)) a))
        ∙ coefficients-zero (fst (fst (Eval.sphere-equiv ℤ/2 n)) a)

      pi-zero : Detect.π-zero (suc n) f
      pi-zero x = isoFunInjective (equivToIso (fst Coordinate.coordinate)) _ _
        (cong (λ z → fst (fst Coordinate.coordinate) (fst (πHom (suc n) f) z))
          (sym (Iso.sec (fst (π'Gr≅πGr (suc n) X)) x))
        ∙ sym (Eval.eval-π-compatible n X ℤ/2 f (Iso.inv (fst (π'Gr≅πGr (suc n) X)) x))
        ∙ all-spheres-zero (Iso.inv (fst (π'Gr≅πGr (suc n) X)) x)
        ∙ sym (IsGroupHom.pres1 (snd Coordinate.coordinate)))

      null : f ≡ const∙ X X
      null = Detect.EM-π-zero→null ℤ/2 ℤ/2 (suc n) f pi-zero

    reduced-zero : (r : E.coHomRed degree ℤ/2 X)
      → fst evaluation (ST.map fst r) ≡ zero2
      → ST.map fst r ≡ E.0ₕ degree
    reduced-zero = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      (λ f vanishes → cong ST.∣_∣₂ (cong fst (ForMap.null f vanishes)))

    reduced = fst (E.coHom≅coHomRed (suc n) ℤ/2 X)

  evaluation-zero : (x : E.coHom degree ℤ/2 (typ X))
    → fst evaluation x ≡ zero2 → x ≡ E.0ₕ degree
  evaluation-zero x vanishes = sym (retEq reduced x)
    ∙ reduced-zero (fst reduced x) (cong (fst evaluation) (retEq reduced x) ∙ vanishes)

  scalar-class : fst ℤ/2 → E.coHom degree ℤ/2 (typ X)
  scalar-class = ℤ/2-rec (E.0ₕ degree) fundamental

  scalar-evaluation : (c : fst ℤ/2) → fst evaluation (scalar-class c) ≡ c
  scalar-evaluation = ℤ/2-elim (IsGroupHom.pres1 (snd evaluation)) fundamental-one

  fundamental-group-iso : AbGroupIso (E.coHomGr degree ℤ/2 (typ X)) ℤ/2
  fundamental-group-iso = BijectionIso→GroupIso bijection
    where
    bijection : BijectionIso (AbGroup→Group (E.coHomGr degree ℤ/2 (typ X))) (AbGroup→Group ℤ/2)
    BijectionIso.fun bijection = evaluation
    BijectionIso.inj bijection = evaluation-zero
    BijectionIso.surj bijection c = PT.∣ scalar-class c , scalar-evaluation c ∣₁

  actual-coordinate : (x : E.coHom degree ℤ/2 (typ X))
    → Iso.fun (fst fundamental-group-iso) x ≡ fst evaluation x
  actual-coordinate x = refl
