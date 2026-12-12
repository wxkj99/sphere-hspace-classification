{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelUnitNormalization where

-- Degree-zero coefficient normalization with its specified constant
-- unit.  This uses only connectivity of K_m and coefficient functoriality.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupHom≡; compGroupHom; idGroupHom; invGroupIso; GroupIso→GroupHom; GroupIso→GroupEquiv)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionBorelEMLowDegree as Low
import Hopf.StableRecognitionFiniteCoefficientCoordinates as Change
import Hopf.StableRecognitionBorelCoefficientMaps as Maps
import Hopf.StableRecognitionBorelConstantCoefficients as Constant

module At (m : ℕ) (positive : 0 < m) (A : Type) (p : ℕ) where
  private
    module U = Low.Zero m positive ℤ/2
    module C = Maps.At A p

  counit : AbGroupHom (E.coHomGr 0 ℤ/2 (Low.K m)) ℤ/2
  counit = GroupIso→GroupHom (invGroupIso U.unit-group-iso)

  unit-counit : compGroupHom (Constant.unit (Low.K m)) counit ≡ idGroupHom
  unit-counit = GroupHom≡ (funExt (Iso.ret U.unit-iso))

  private
    module N = Change.Change A p (E.coHomGr 0 ℤ/2 (Low.K m)) ℤ/2
      (GroupIso→GroupEquiv (invGroupIso U.unit-group-iso))

  coordinates : Iso (E.coHom p (E.coHomGr 0 ℤ/2 (Low.K m)) A) (E.coHom p ℤ/2 A)
  coordinates = N.changeIso

  normalize : E.coHom p (E.coHomGr 0 ℤ/2 (Low.K m)) A → E.coHom p ℤ/2 A
  normalize = Iso.fun coordinates

  insert : E.coHom p ℤ/2 A → E.coHom p (E.coHomGr 0 ℤ/2 (Low.K m)) A
  insert = Constant.insert (Low.K m) A p

  normalize-insert : (x : E.coHom p ℤ/2 A) → normalize (insert x) ≡ x
  normalize-insert x = sym (C.composition (Constant.unit (Low.K m)) counit x)
    ∙ cong (λ f → C.map f x) unit-counit ∙ C.identity x

  inverse-is-insert : (x : E.coHom p ℤ/2 A) → Iso.inv coordinates x ≡ insert x
  inverse-is-insert x = isoFunInjective coordinates _ _
    (Iso.sec coordinates x ∙ sym (normalize-insert x))
