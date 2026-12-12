{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedLongRelativeJValue where

-- At length t=s+1 the raw differential is the actual long J after the
-- actual long K, with specified stage/degree coordinates. It covers
-- the actual d_(s+2). Thus signed raw relative identities can be
-- transferred along an actual surjective WindowMap.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCouple using (ExactAt)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose)
import Hopf.StableRecognitionDerivedLongRelativePages as BridgeAPI
import Hopf.StableRecognitionLongRelativeCycles as Diagram
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionLinearRepresentativeNaturality as Representative

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  private
    module Bridge = BridgeAPI.Sections B F M

  module At (s a k : ℕ) where
    private
      module C = Bridge.At s a k

    source-coordinate : LinearIso (Bridge.Root.Raw.Source s a k) C.Diagram.P
    source-coordinate = path-iso (Bridge.Initial.source s a k)

    j-value : (x : fst C.Diagram.P)
      → fst C.to-page (fst C.Diagram.long-j x)
        ≡ fst C.Page.page (fst C.Page.j-cycle (fst (LinearIso.backward source-coordinate) x))
    j-value x = cong (fst C.Page.page) (C.Page.Z.path (Raw.value x))
      where
      module Raw = Representative.JRepresentative
        (Bridge.Root.Raw.root-j s a k) C.Diagram.short-j C.Diagram.long-j C.Diagram.restrict
        (compLeftModuleHom C.representative C.Page.Z.inclusion)
        source-coordinate C.middle-coordinate (Bridge.Initial.j-square s a k)
        C.original-class C.Diagram.j-square

