{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedLongRelativePreviousRepresentative where

-- A next-length representative is literally a previous root cycle
-- with a stronger lifting condition. Its specified native current
-- cycle has the value of that same original representative. No new
-- long-relative restriction-map or representative choice is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.Module
import Hopf.StableRecognitionDerivedLongRelativePages as Bridge
import Hopf.StableRecognitionDerivedLongRelativeNextCycle as Native
import Hopf.StableRecognitionIndexedCyclePresentation as Presentation

module At (B : Type) (F : B → Type) (M s a k : ℕ) where
  private
    module All = Bridge.Sections B F M
    module Current = All.At s (suc (s + a)) (suc k)
    module Next = All.At (suc s) a k
    module N = Native.Sections.At B F M s a k
    module Build = Presentation.Construction All.P.initial
    module Raw = Build.Raw
    old-page = Build.Presentation.page (Build.all-pages s (suc (s + a)) (suc k))

  representative : LeftModuleHom Next.Diagram.L Current.Page.Z.module-of
  representative = compLeftModuleHom Next.representative
    (compLeftModuleHom Next.Page.to-nested
      (compLeftModuleHom (Raw.forget s a k) Current.Page.from-nested))

  original-value : ∀ x → fst (fst representative x) ≡ fst (fst Next.representative x)
  original-value x = refl

  native-cycle-value : ∀ x
    → fst (fst N.cycle x) ≡ fst Current.Page.page (fst representative x)
  native-cycle-value x = cong (fst old-page) (Raw.Z.path s (suc (s + a)) (suc k) refl)

  same-original : (z : Current.Page.Z.Carrier) (x : fst Next.Diagram.L)
    → fst z ≡ fst (fst Next.representative x)
    → fst Current.Page.page z ≡ fst (fst N.cycle x)
  same-original z x same = cong (fst Current.Page.page)
    (Current.Page.Z.path (same ∙ sym (original-value x)))
    ∙ sym (native-cycle-value x)
