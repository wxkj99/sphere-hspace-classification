{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelAdjacentSectionNative where

-- Compare the actual short product used by P0 with the original
-- pointwise adjacent product assembled into full sections.  All three
-- length-one fibre path equivalences, including their inverses and
-- basepoint paths, are kept before any homotopy group is taken.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionWhiteheadAdjacentCanonicalPairing as Adjacent
import Hopf.StableRecognitionWhiteheadOneSidedRelative as Relative
import Hopf.StableRecognitionBorelCanonicalAdjacent as Pointwise
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionDependentFiberPath as Inverse
import Hopf.StableRecognitionDependentFiberPathForward as Forward
import Hopf.StableRecognitionDependentFiberPairingConjugation as Conjugate

module At (B : Type) (F : B → Type) (M N w v n m : ℕ) where
  private
    a = suc w
    b = suc v
    module A = Adjacent.At B F M N w v 0 n m
    module X = A.X.R
    module Y = A.Y.R
    module Z = A.Z.R
    module P (z : B) = Pointwise.At (F z) M N a v
    module R (z : B) = Relative.First (F z) M N a v 0

    module G = Conjugate.At B
      X.S.upper X.S.lower-stage Y.S.upper Y.S.lower-stage Z.S.upper Z.S.lower-stage
      X.S.upper X.S.lower-stage Y.S.upper Y.S.lower-stage Z.S.upper Z.S.lower-stage
      X.S.transition Y.S.transition Z.S.transition X.adjacent Y.adjacent Z.adjacent
      (λ z → ≃∙map (invEquiv∙ (P.left-coordinate z)))
      (λ z → ≃∙map (invEquiv∙ (P.right-coordinate z)))
      (λ z → ≃∙map (P.target-coordinate z)) R.pairing

    module PX = Inverse.At B X.S.upper X.S.lower-stage
    module PY = Inverse.At B Y.S.upper Y.S.lower-stage
    module PZ = Forward.At B Z.S.upper Z.S.lower-stage

    left-path = PX.inverse X.S.transition X.adjacent X.short-family-path
    right-path = PY.inverse Y.S.transition Y.adjacent Y.short-family-path
    target-path = PZ.forward Z.S.transition Z.adjacent Z.short-family-path

    assemble = Dependent.Pairing.pairing B X.S.upper X.S.lower-stage
      Y.S.upper Y.S.lower-stage Z.S.upper Z.S.lower-stage X.adjacent Y.adjacent Z.adjacent

  original : A.X.R.R.Actual.F.target-fiber ⋀∙ A.Y.R.R.Actual.F.target-fiber
    →∙ Ω A.Z.R.R.Actual.F.target-fiber
  original = assemble P.original

  opaque
    comparison : A.short-pairing ≡ original
    comparison =
      cong (λ h → Ω→ h ∘∙ (A.S.short-pairing ∘∙
        (≃∙map (invEquiv∙ A.X.short-coordinate) ⋀→∙ ≃∙map (invEquiv∙ A.Y.short-coordinate))))
        (sym target-path)
      ∙ cong (λ h → Ω→ (PZ.assembled Z.S.transition Z.adjacent Z.short-family-path)
          ∘∙ (A.S.short-pairing ∘∙ h)) (cong₂ _⋀→∙_ (sym left-path) (sym right-path))
      ∙ G.comparison
      ∙ sym (cong assemble (funExt P.comparison))
