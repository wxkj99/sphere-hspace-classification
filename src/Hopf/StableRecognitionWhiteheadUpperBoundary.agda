{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadUpperBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Group using (GroupStr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadLongRelativePairing as Pairing
import Hopf.StableRecognitionWhiteheadLongUpperCorner as Upper
import Hopf.StableRecognitionWhiteheadLongLayers as Layers
import Hopf.StableRecognitionRelativeUpperBoundary as Boundary
import Hopf.StableRecognitionWhiteheadPairingBoundary as Full
import Hopf.StableRecognitionRelativeSmashJointActual as Source
import Hopf.StableRecognitionRelativeAssemblyJoint as Assembly
import Hopf.StableRecognitionDoubleFiberJointPointed as Joint
import Hopf.StableRecognitionPointedLoopNormalization as Normalize
import Hopf.StableRecognitionFiberNaturality as Natural

-- The actual finite-length pairing now has an integral boundary
-- equation in terms of the two actual row lifts from the common upper
-- corner.  Identifying those arms with the selected shifted relative
-- products is a separate, explicitly retained obligation.
module At (A : Type) (M N a v u : ℕ) (range : 3 ≤ a + suc v) where
  private
    b = suc v
    t = suc u
    module P = Pairing.At A M N a b t
    module C = P.C
    module U = Upper.At A M N a b t
    module G = Boundary.At (typ U.upper-space) (typ C.C₁) (pt U.upper-space)
      (fst U.r) C.av C.bh U.μ₁₁ C.μ₁₀ C.μ₀₁ U.e₁₁v C.H
    module L = Layers.At C.Z (t + C.c) t
    module PB = Full.At A M N a v u range
    module S = Source.At (C.P.Left.space∙ (t + a)) (C.P.Right.space∙ (t + b))
      (typ (C.P.Left.space∙ a)) (typ (C.P.Right.space∙ b)) (fst C.i) (fst C.j)
    module E = Assembly.At.WithInterchange
      (C.P.Left.space∙ (t + a)) (C.P.Right.space∙ (t + b))
      (typ (C.P.Left.space∙ a)) (typ (C.P.Right.space∙ b))
      (fst C.i) (fst C.j) C.δ P.commutes-agrees

  Domain Target : Pointed₀
  Domain = PB.Domain
  Target = G.F.F

  private
    joint : Domain →∙ G.Domain
    joint = Joint.map C.Faces.source ∘∙ (≃∙map P.source-comparison ∘∙ P.S.map)

    difference : Domain →∙ Ω C.C₁
    difference = G.Diff.difference ∘∙ joint

    module Normal = Normalize.At Domain C.C₁ PB.value

    difference-value : (z : typ Domain)
      → fst difference z ≡ PB.value z
    difference-value z = G.difference-value (fst joint z)
      ∙ cong G.raw-boundary (E.joint-formula (fst P.S.map z) ∙ S.formula z)

    difference-normalization : difference ≡ PB.boundary-map
    difference-normalization = Normal.normalize difference (funExt difference-value)

    pointed-projection-to-difference : PB.actual-projection ≡ difference
    pointed-projection-to-difference = PB.pointed-boundary ∙ sym difference-normalization

    projection-to-difference : (n : ℕ) (x : fst (πGr n Domain))
      → fst (πHom n PB.actual-projection) x ≡ fst (πHom n difference) x
    projection-to-difference n x =
      cong (λ h → fst (πHom n h) x) pointed-projection-to-difference

  left-arm right-arm : Domain →∙ Target
  left-arm = G.left ∘∙ joint
  right-arm = G.right ∘∙ joint

  connect : Ω C.C₁ →∙ Target
  connect = G.F.connect

  actual-projection : Domain →∙ Ω C.C₁
  actual-projection = PB.actual-projection

  homogeneous : isHomogeneous Target
  homogeneous = L.homogeneous

  -- The integral action identity is already uniform at the level of
  -- actual points.  It can therefore be assembled over an arbitrary
  -- parameter type before applying π to a section fiber.
  action-value : (z : typ Domain)
    → fst G.F.action (fst left-arm z , fst actual-projection z)
      ≡ fst right-arm z
  action-value z = cong (λ p → fst G.F.action (fst left-arm z , p))
      (cong (λ h → fst h z) pointed-projection-to-difference)
    ∙ cong (λ h → fst h (fst joint z)) (G.Diff.action-equation homogeneous)

  module OnHomotopy (n : ℕ) where
    private
      module R = G.OnHomotopy L.homogeneous n
      module TG = GroupStr (snd (πGr n Target))

    opaque
      boundary-as-two-arms : (x : fst (πGr n Domain))
        → fst (πHom n connect) (fst (πHom n actual-projection) x)
          ≡ TG._·_ (TG.inv (fst (πHom n left-arm) x)) (fst (πHom n right-arm) x)
      boundary-as-two-arms x = cong (fst (πHom n connect))
          (projection-to-difference n x
           ∙ Natural.π-compose n G.Diff.difference joint x
           ∙ cong (λ h → fst (πHom n h) (fst (πHom n joint) x)) G.normalized-difference)
        ∙ R.boundary-difference (fst (πHom n joint) x)
        ∙ cong₂ TG._·_
            (cong TG.inv (sym (Natural.π-compose n G.left joint x)))
            (sym (Natural.π-compose n G.right joint x))
