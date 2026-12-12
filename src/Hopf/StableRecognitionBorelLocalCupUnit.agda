{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalCupUnit where

-- The actual ordinary fibre cup unit acts on arbitrary coefficient
-- EM sections and arbitrary local cohomology classes.  The same
-- chosen local trivialization sends this unit to the constant unit.
-- No recognition or finite spanning hypothesis occurs.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionBorelCoefficientCup as Coefficient
import Hopf.StableRecognitionBorelCoefficientCupZeroAction as Action
import Hopf.StableRecognitionBorelLocalPureCup as LocalCup
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalTrivialization as Trivialization
import Hopf.StableRecognitionLocalTrivializationNaturality as Natural

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (q : ℕ) where
  private
    module C (b : typ B) = Coefficient.Coefficients (F b) 0 q
    module Left = Local.At (typ B) C.C
    module Right = Local.At (typ B) C.D
    module Actual = LocalCup.At B F connected 0 q

  coefficient-unit : (b : typ B) → Cohomology.coHom 0 ℤ/2 (F b)
  coefficient-unit b = Cup.1ₕ {G'' = ℤ/2Ring}

  private
    module Unit (b : typ B) = Action.At (C.C b) (C.D b) (C.tensor-hom b)
      (coefficient-unit b) (Cup.1ₕ-⌣ {G'' = ℤ/2Ring} q)
    module T = Trivialization.Trivialize B connected C.C
    module N = Natural.Units B connected C.C coefficient-unit

  section-unit : Left.H 0
  section-unit = ST.∣ coefficient-unit ∣₂

  cochains-action : (p : ℕ) → Right.Cochains p →∙ Right.Cochains p
  fst (cochains-action p) y b = C.Operation.cup b 0 p (coefficient-unit b) (y b)
  snd (cochains-action p) = funExt λ b → snd (C.Operation.right b 0 p (coefficient-unit b))

  cochains-identity : (p : ℕ) → cochains-action p ≡ id∙ (Right.Cochains p)
  cochains-identity p = →∙Homogeneous≡
    (isHomogeneousPi (λ b → isHomogeneousEM {G = C.D b} p))
    (funExt λ y → funExt λ b → Unit.value b p (y b))

  local-left : (p : ℕ) (y : Right.H p) → Actual.cup 0 p section-unit y ≡ y
  local-left p = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ y → cong ST.∣_∣₂ (funExt λ b → Unit.value b p (y b)))

  ordinary-unit : Iso.fun (fst (T.cohomology 0)) section-unit
    ≡ ST.∣ (λ _ → coefficient-unit (pt B)) ∣₂
  ordinary-unit = cong ST.∣_∣₂ (funExt N.normalization)

  ordinary-left : (p : ℕ) (y : Right.H p)
    → Iso.fun (fst (Trivialization.Trivialize.cohomology B connected C.D p))
        (Actual.cup 0 p section-unit y)
      ≡ Iso.fun (fst (Trivialization.Trivialize.cohomology B connected C.D p)) y
  ordinary-left p y = cong
    (Iso.fun (fst (Trivialization.Trivialize.cohomology B connected C.D p))) (local-left p y)
