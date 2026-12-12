{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedLongRelativeNextCycle where

-- A long representative at the next length has a specified current
-- cycle whose actual homology class is its actual next-page value.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
import Hopf.StableRecognitionDerivedLongRelativePages as BridgeAPI
import Hopf.StableRecognitionIndexedCyclePresentation as Presentation
import Hopf.StableRecognitionNextProductTransfer as Transfer

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  module Bridge = BridgeAPI.Sections B F M
  module P = Bridge.P
  module Build = Presentation.Construction P.initial

  module At (s a k : ℕ) where
    module Next = Bridge.At (suc s) a k
    module Step = Build.Step s (Build.all-pages s) a k
    module H = Homology (P.window s a k)

    cycle : LeftModuleHom Next.Diagram.L H.Cycles.H₁-module
    cycle = compLeftModuleHom Next.representative
      (compLeftModuleHom Next.Page.to-nested Step.to-cycle)

    class-value : ∀ x → H.cycle-class (fst cycle x) ≡ fst Next.to-page x
    class-value x = refl

    cover : Transfer.CycleCover (P.window s a k)
    cover .Transfer.CycleCover.source = Next.Diagram.L
    cover .Transfer.CycleCover.cycle = cycle
    cover .Transfer.CycleCover.onto = Next.onto
