{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadLongLESCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.HITs.SetTruncation as ST
import Cubical.Homotopy.Group.LES as LES
open import Hopf.StableRecognitionLongRelativeCycles using (LongDiagram)
import Hopf.StableRecognitionWhiteheadLongRestriction as Restriction
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionFiberPathLESCoordinates as Path

inclusion-normalization : {A B : Pointed₀} (f : A →∙ B) (n : ℕ)
  (x : fst (πGr n (fiber∙ f)))
  → fst (LES.πLES.fib→A f n) x ≡ fst (πHom n (Path.inclusion f)) x
inclusion-normalization f n x = funExt⁻
  (cong ST.map (cong fst (LES.Ω^fibf→A≡ (suc n) f))) x

-- These are exactly the original long-j/long-k in LongDiagram, and
-- exactly the long-fiber equivalence used by LongIntegralPairing.
-- In particular long-k is normalized from the library's recursive LES
-- inclusion; it is not assumed judgmentally to be π(fst).
module At (B : Type) (F : B → Type) (M a s n : ℕ) where
  module R = Restriction.Sections B F M a s n
  module D = LongDiagram R.diagram
  module S = Sections.Layer B F M a (suc s)

  forward : R.Actual.F.source-fiber →∙ S.layer
  forward = ≃∙map R.long-fiber-equivalence

  backward : S.layer →∙ R.Actual.F.source-fiber
  backward = ≃∙map (invEquiv∙ R.long-fiber-equivalence)

  include : S.layer →∙ R.Actual.F.source-upper
  include = fst , refl

  j-forward : (x : fst D.P)
    → fst (πHom (suc n) forward) (fst D.long-j x)
      ≡ fst (LES.πLES.B→fib S.section-transition (suc n)) x
  j-forward = Path.boundary-forward R.Actual.F.source R.canonical-long
    R.composite-normalization (suc n)

  j-backward : (x : fst D.P)
    → fst (πHom (suc n) backward)
        (fst (LES.πLES.B→fib S.section-transition (suc n)) x)
      ≡ fst D.long-j x
  j-backward = Path.boundary-backward R.Actual.F.source R.canonical-long
    R.composite-normalization (suc n)

  k-forward : (x : fst D.L)
    → fst (πHom (suc n) include) (fst (πHom (suc n) forward) x)
      ≡ fst D.long-k x
  k-forward x = Path.inclusion-forward R.Actual.F.source R.canonical-long
      R.composite-normalization (suc n) x
    ∙ sym (inclusion-normalization R.Actual.F.source (suc n) x)

  k-backward : (x : fst (πGr (suc n) S.layer))
    → fst D.long-k (fst (πHom (suc n) backward) x)
      ≡ fst (πHom (suc n) include) x
  k-backward x = inclusion-normalization R.Actual.F.source (suc n)
      (fst (πHom (suc n) backward) x)
    ∙ Path.inclusion-backward R.Actual.F.source R.canonical-long
      R.composite-normalization (suc n) x
