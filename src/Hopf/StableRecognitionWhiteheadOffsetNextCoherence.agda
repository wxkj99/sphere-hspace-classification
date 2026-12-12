{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetNextCoherence where

-- The independently decoded finite E-map at the next page is the
-- actual H-map of the finite native WindowMap. This is proved on the
-- specified native cycles and then on the genuine quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionWhiteheadOffsetPages as Step
import Hopf.StableRecognitionWhiteheadFiniteOffsetPages as Finite
import Hopf.StableRecognitionWhiteheadOffsetNativeWindows as Native
import Hopf.StableRecognitionIndexedCoupleMap as Map
import Hopf.StableRecognitionIndexedShiftWindow as Shift
import Hopf.StableRecognitionIndexedShiftWindowFinite as Repeated
import Hopf.StableRecognitionIndexedShiftWindowNaturality as Natural
import Hopf.StableRecognitionWindowMapComposition as Composition

module One (B : Type) (F : B → Type) (M s a k : ℕ) where
  private
    module S = Pages.Sections B F M
    module T = Pages.Sections B F (suc M)
    f = Step.Sections.page-map B F M s
    first = Map.OnMap.Next.window-map f a k
    second = Shift.At.Next.window-map (T.page s) a k

  map : WindowMap (S.window s a k) (T.window s (suc a) (suc k))
  map = Composition.compose first second

  module H = InducedWindow map

  on-cycle : (x : H.HW.Cycles.H₁)
    → fst (Step.Sections.E-map B F M (suc s) a k) (H.HW.cycle-class x)
      ≡ H.HV.cycle-class (fst H.cycle-map x)
  on-cycle x = cong H.HV.cycle-class (H.HV.Cycles.cycle-path refl)

module Sections (B : Type) (F : B → Type) where
  private
    module P (M : ℕ) = Pages.Sections B F M
    module O = Finite.Sections B F

  module Recursion (amount M s a k : ℕ) where
    private
      module Current = Native.At B F (suc amount) M s a k
      module First = One B F M s a k
      module Rest = Native.At B F amount (suc M) s (suc a) (suc k)
      f = O.map amount (suc M) s
      module Last = P (height amount (suc M))

    center-value : (x : fst (Window.center (P.window M s a k)))
      → fst (WindowMap.center-map Current.map) x
        ≡ fst (WindowMap.center-map Rest.map) (fst (WindowMap.center-map First.map) x)
    center-value x = cong
      (fst (WindowMap.center-map (Repeated.At.map (Last.page s) amount (suc a) (suc k))))
      (Natural.At.center-square f a k
        (fst (Step.Sections.E-map B F M s (suc (s + a)) (suc k)) x))

  on-cycle : (amount M s a k : ℕ)
    (x : Homology.Cycles.H₁ (P.window M s a k))
    → fst (fst (O.E-equivalence amount M (suc s) a k)) (Homology.cycle-class (P.window M s a k) x)
      ≡ Homology.cycle-class (P.window (height amount M) s (height amount a) (height amount k))
        (fst (InducedWindow.cycle-map (Native.At.map B F amount M s a k)) x)
  on-cycle zero M s a k x =
    cong (λ e → fst (LinearIso.forward e) (Homology.cycle-class (P.window M s a k) x))
      (path-iso-refl (P.E M (suc s) a k))
    ∙ cong (Homology.cycle-class (P.window M s a k))
        (Homology.Cycles.cycle-path (P.window M s a k) refl)
  on-cycle (suc amount) M s a k x =
    cong (fst (fst (O.E-equivalence amount (suc M) (suc s) (suc a) (suc k))))
      (One.on-cycle B F M s a k x)
    ∙ on-cycle amount (suc M) s (suc a) (suc k)
        (fst (One.H.cycle-map B F M s a k) x)
    ∙ cong (Homology.cycle-class (P.window (height amount (suc M)) s
        (height amount (suc a)) (height amount (suc k))))
        (Homology.Cycles.cycle-path (P.window (height amount (suc M)) s
          (height amount (suc a)) (height amount (suc k)))
          (sym (Recursion.center-value amount M s a k (fst x))))

  next-value : (amount M s a k : ℕ) (x : fst (P.E M (suc s) a k))
    → fst (fst (O.E-equivalence amount M (suc s) a k)) x
      ≡ fst (fst (Native.At.next-page-equivalence B F amount M s a k)) x
  next-value amount M s a k = SQ.elimProp (λ _ → SQ.squash/ _ _) (on-cycle amount M s a k)
