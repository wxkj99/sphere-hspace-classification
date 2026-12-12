{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedLongRelativeCycleCover where

-- The long-relative map covers the actual flat cycle submodule,
-- not only its page quotient. This is the constructive input for
-- defining cycle products by their common initial-page value.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
import Hopf.StableRecognitionDerivedLongRelativePages as Bridge

module At (B : Type) (F : B → Type) (M s a k : ℕ) where
  private
    module P = Bridge.Sections.At B F M s a k

  onto : isSurjection (fst P.representative)
  onto z = PT.map (λ { (x , px) → x ,
    cong (fst (LinearIso.backward P.cycle-coordinates)) px
      ∙ LinearIso.retract P.cycle-coordinates z })
    (P.Long.onto (fst (LinearIso.forward P.cycle-coordinates) z))
