{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadPairingBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π; πHom)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionFiberPasting as Pasting
import Hopf.StableRecognitionDoubleFiberJointProjection as Joint
import Hopf.StableRecognitionWhiteheadLongRelativePairing as Pairing
import Hopf.StableRecognitionRelativeSmashJointActual as Source
import Hopf.StableRecognitionRelativeAssemblyJoint as Assembly
import Hopf.StableRecognitionRelativeChosenBoundaryFormula as TargetBoundary
import Hopf.StableRecognitionBorelWhiteheadTargetProjection as TargetProjection
import Hopf.StableRecognitionPointedLoopNormalization as Normalize

-- Full source + actual target, not only a map on the intermediate
-- double fiber.  The two source null paths are handled jointly so
-- their common vertex transport is preserved.
module At (A : Type) (M N a v u : ℕ) (range : 3 ≤ a + suc v) where
  b t : ℕ
  b = suc v
  t = suc u
  private
    module P = Pairing.At A M N a b t
    module C = P.C
    module S = Source.At (C.P.Left.space∙ (t + a)) (C.P.Right.space∙ (t + b))
      (typ (C.P.Left.space∙ a)) (typ (C.P.Right.space∙ b)) (fst C.i) (fst C.j)
    module E = Assembly.At.WithInterchange
      (C.P.Left.space∙ (t + a)) (C.P.Right.space∙ (t + b))
      (typ (C.P.Left.space∙ a)) (typ (C.P.Right.space∙ b))
      (fst C.i) (fst C.j) C.δ P.commutes-agrees
    module TF = TargetBoundary.Faces C.av C.bh C.α C.β
      C.μ₁₀ C.μ₀₁ C.μ₀₀ C.s C.δ C.e₁₀ C.e₀₁
    module TC = TF.Completed C.H C.cube C.TargetLayer.homogeneous
    module TB = TC.WithProjection (TargetProjection.At.first A M N a b u)

  Domain : Pointed₀
  Domain = fiber∙ C.i ⋀∙ fiber∙ C.j

  joint-value : typ (Joint.joint P.S.Q.square) → typ (Ω C.C₁)
  joint-value (z , p , q) = sym (Pasting.action C.μ₁₀ p)
    ∙ ((λ i → fst (C.H i) z) ∙ Pasting.action C.μ₀₁ q)

  value : typ Domain → typ (Ω C.C₁)
  value z = joint-value (S.value z)

  value-generator : (x : typ (fiber∙ C.i)) (y : typ (fiber∙ C.j))
    → value (inr (x , y)) ≡ joint-value (S.standard-generator x y)
  value-generator x y = cong joint-value (S.value-generator x y)

  private
    module Normal = Normalize.At Domain C.C₁ value

    source-map = ≃∙map P.source-comparison ∘∙ P.S.map

    projected : Domain →∙ Ω C.C₁
    projected = TC.P.projection ∘∙ (C.relative-target ∘∙ source-map)

    projected-value : (z : typ Domain) → fst projected z ≡ value z
    projected-value z = TB.boundary
        (fst (fst w)) (snd (fst w)) (snd w)
      ∙ cong joint-value (E.joint-formula (fst P.S.map z) ∙ S.formula z)
      where w = fst source-map z

  actual-projection : Domain →∙ Ω C.C₁
  actual-projection = Ω→ {A = fiber∙ C.s} {B = C.C₁} (fst , refl) ∘∙ P.relative-pairing

  boundary-map : Domain →∙ Ω C.C₁
  boundary-map = Normal.normalized

  -- Both source null paths and the chosen target row homotopy now
  -- have uniform, actual formulas.  No merely inhabited face is
  -- eliminated here, so this equality may be used under dependent Π.
  pointed-boundary : actual-projection ≡ boundary-map
  pointed-boundary =
    cong (Ω→ {A = fiber∙ C.s} {B = C.C₁} (fst , refl) ∘∙_)
      (P.Assemble.assembly-formula C.relative-target)
    ∙ cong (_∘∙ (C.relative-target ∘∙ source-map)) TC.P.projection-is-loop
    ∙ Normal.normalize projected (funExt projected-value)

  homotopy-boundary : (n : ℕ) (x : π (suc n) Domain)
    → fst (πHom n actual-projection) x ≡ fst (πHom n boundary-map) x
  homotopy-boundary n x = cong (λ h → fst (πHom n h) x) pointed-boundary
