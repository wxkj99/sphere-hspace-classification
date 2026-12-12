{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelDueFamilyDifferential where

-- The due-page differential of the original mapped FAMILY, with the
-- actual outgoing coordinate.  Both page and total witnesses are
-- transported as part of the statement.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard; offset)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelUniversalPositive as Universal
import Hopf.StableRecognitionBorelMappedPositive as Mapped
import Hopf.StableRecognitionBorelDueDifferential as Due
import Hopf.StableRecognitionOffsetWindowLowerCoordinates as Lower
import Hopf.StableRecognitionGridOutgoingInto as Outgoing

row : (w : ℕ) → 0 < w → 0 + suc (predℕ w) ≡ w
row zero positive = Empty.rec (¬-<-zero positive)
row (suc n) positive = refl

column : (w : ℕ) (positive : 0 < w) → suc w ≡ 0 + suc (suc (predℕ w))
column w positive = cong suc (sym (row w positive))

module At (w D : ℕ) (positive : 0 < w) (target-bound : suc w ≤ D)
  (A : Pointed₀) (theta : A →∙ EM∙ ℤ/2 (suc w)) where
  private
    module P = Finite.At (typ A) (Path.At.Fiber A) D
    module Out = Outgoing.Over Integral.ℤRing

  Statement : (pages : suc (predℕ w) ≤ guard D) (total : w ≤ guard D) → Type
  Statement pages total =
    fst (Window.down (P.Step.Concrete.actual-window (predℕ w) 0 w pages total))
      (Mapped.source-family w D positive target-bound A theta (predℕ w) ≤-refl)
    ≡ fst (Out.into (predℕ w) (P.page (predℕ w)) 0 w (suc w) 0
        (column w positive) (row w positive))
      (Mapped.target-family w D positive target-bound A theta (predℕ w) ≤-refl)

  raw : Statement (Due.pages w D positive target-bound) (Universal.source-total w D target-bound)
  raw = critical w D positive target-bound A theta
    where
    critical : (w D : ℕ) (positive : 0 < w) (bound : suc w ≤ D)
      (A : Pointed₀) (theta : A →∙ EM∙ ℤ/2 (suc w))
      → let module Local = Finite.At (typ A) (Path.At.Fiber A) D
         in fst (Window.down (Due.Source.Step.Concrete.actual-window w D positive bound A))
              (Mapped.source-family w D positive bound A theta (predℕ w) ≤-refl)
            ≡ fst (Out.into (predℕ w) (Local.page (predℕ w)) 0 w (suc w) 0
                (column w positive) (row w positive))
              (Mapped.target-family w D positive bound A theta (predℕ w) ≤-refl)
    critical zero D positive bound A theta = Empty.rec (¬-<-zero positive)
    critical (suc n) D positive bound A theta =
      cong (fst (Window.down S.Concrete.actual-window))
        (Mapped.source-family-critical (suc n) D positive bound A theta)
      ∙ Due.transgression (suc n) D positive bound A theta
      ∙ L.actual-to-lower (Mapped.target (suc n) D positive bound A theta)
      ∙ sym (Out.same-column n (CriticalPages.page n) 0 (suc n) 0 refl
          (Mapped.target (suc n) D positive bound A theta))
      ∙ cong (fst (Out.into n (CriticalPages.page n) 0 (suc n) (suc (suc n)) 0 refl refl))
        (sym (Mapped.target-family-critical (suc n) D positive bound A theta))
      where
      module CriticalPages = Finite.At (typ A) (Path.At.Fiber A) D
      module S = Due.Source.Step (suc n) D positive bound A
      module L = Lower.At (typ A) (Path.At.Fiber A) (offset D) n 0 (suc n) S.next-position 0 refl

  value : (pages : suc (predℕ w) ≤ guard D) (total : w ≤ guard D) → Statement pages total
  value pages total = subst2 Statement (isProp≤ _ pages) (isProp≤ _ total) raw
