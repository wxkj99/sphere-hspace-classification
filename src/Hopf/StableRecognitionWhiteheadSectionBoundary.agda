{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadSectionBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_)
open import Cubical.Algebra.Group using (GroupStr)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; GrIso-πΩ-π)
import Cubical.Homotopy.Group.LES as LES
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionDependentFiberAction as Action
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadLongUpperCorner as Upper
import Hopf.StableRecognitionWhiteheadUpperBoundary as Boundary
import Hopf.StableRecognitionLESBasicSign as Sign
import Hopf.StableRecognitionLESBoundaryNaturality as Basic

-- The original relative pairing is assembled over B before π is
-- applied.  This proof does not turn pointwise π equalities into an
-- equality on sections, and needs no connectivity of the section type.
module At (B : Type) (F : B → Type) (M N a v u : ℕ)
  (range : 3 ≤ a + suc v) where
  private
    b = suc v
    t = suc u
    module C (z : B) = Cube.At (F z) M N a b t
    module U (z : B) = Upper.At (F z) M N a b t
    module P (z : B) = Boundary.At (F z) M N a v u range
    module S = Sections.At B F M N a b t
    module X = Sections.Layer B F M a t
    module Y = Sections.Layer B F N b t
    module EX = Dependent.Map B X.upper X.lower-stage X.transition
    module EY = Dependent.Map B Y.upper Y.lower-stage Y.transition
    module A = Action.At B (λ z → U.upper-space z) (λ z → typ (C.C₁ z))
      (λ z → fst (U.r z))

  Domain Target Stage : Pointed₀
  Domain = S.left-layer ⋀∙ S.right-layer
  Target = A.Section.F
  Stage = A.Section.B∙

  private
    module AM = A.Maps Domain

    evaluate : (z : B) → Domain →∙ P.Domain z
    evaluate z = fst (EX.evaluate z) ⋀∙→refl fst (EY.evaluate z)

    left right : (z : B) → Domain →∙ A.Point.F z
    left z = P.left-arm z ∘∙ evaluate z
    right z = P.right-arm z ∘∙ evaluate z

    projection : (z : B) → Domain →∙ Ω (A.Point.B∙ z)
    projection z = P.actual-projection z ∘∙ evaluate z

    action-value : (z : B) (w : typ Domain)
      → fst (A.Point.action z) (fst (left z) w , fst (projection z) w)
        ≡ fst (right z) w
    action-value z w = P.action-value z (fst (evaluate z) w)

    module E = AM.Equation left right projection P.homogeneous action-value

  left-arm right-arm : Domain →∙ Target
  left-arm = E.left-section
  right-arm = E.right-section

  connect : Ω Stage →∙ Target
  connect = A.Section.connect

  transition : A.Section.A∙ →∙ Stage
  transition = (λ h z → fst (U.r z) (h z)) , refl

  -- This is precisely Ω(include) after the existing actual section
  -- pairing.  Its pointwise form agrees by computation with E's loop
  -- assembly, including Ω→'s endpoint concatenations.
  include : S.target-layer →∙ Stage
  include = fst , refl

  actual-projection : Domain →∙ Ω Stage
  actual-projection = Ω→ include ∘∙ S.pairing

  projection-assembly : actual-projection ≡ E.difference-section
  projection-assembly = →∙Homogeneous≡ (isHomogeneousPath (typ Stage) refl) refl

  module OnHomotopy (n : ℕ) where
    private
      module G = GroupStr (snd (πGr n Target))
      module R = E.OnHomotopy n

    boundary-as-two-arms : (x : fst (πGr n Domain))
      → fst (πHom n connect) (fst (πHom n actual-projection) x)
        ≡ G._·_ (G.inv (fst (πHom n left-arm) x))
          (fst (πHom n right-arm) x)
    boundary-as-two-arms x = cong (fst (πHom n connect))
        (cong (λ h → fst (πHom n h) x) projection-assembly)
      ∙ R.boundary-difference x

    private
      module LS = Sign.At transition
      module BN = Basic.Strict (typ A.Section.A∙) (typ Stage)
        (pt A.Section.A∙) (fst transition)

    -- The sign is the actual integral inverse introduced by the
    -- library's recursive fiber/loop coordinates, before passing to
    -- characteristic-two pages.
    les-boundary-as-two-arms : (x : fst (πGr n Domain))
      → fst (LES.πLES.B→fib transition n)
          (Iso.fun (fst (GrIso-πΩ-π {A = Stage} n))
            (fst (πHom n actual-projection) x))
        ≡ Sign.sign (Sign.odd n) (πGr n Target)
          (G._·_ (G.inv (fst (πHom n left-arm) x))
            (fst (πHom n right-arm) x))
    les-boundary-as-two-arms x =
      LS.boundary-coordinate n (fst (πHom n actual-projection) x)
      ∙ cong (Sign.sign (Sign.odd n) (πGr n Target))
        (cong (λ h → fst (πHom n h) (fst (πHom n actual-projection) x))
          BN.basic-normalization
         ∙ boundary-as-two-arms x)
