{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOneSidedOrientation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadOneSidedRelative as Relative
import Hopf.StableRecognitionWhiteheadOneFiberConnect as Connect
import Hopf.StableRecognitionWhiteheadDoubleConnect as First
import Hopf.StableRecognitionWhiteheadSecondDoubleConnect as Second
import Hopf.StableRecognitionWhiteheadDoubleConnectExtensionality as Ext
import Hopf.StableRecognitionSmashDoubleLoopInterchange as Interchange
import Hopf.StableRecognitionLESBoundaryNaturality as Inverse

-- The two one-sided constructions have opposite orientations.  This
-- is an equality of full pointed maps, established before taking π or
-- reducing any integral sign modulo two.
module At (A : Type) (M N w v u : ℕ) where
  private
    a = suc w
    b = suc v
    t = suc u
    module C = Cube.At A M N a b t
    module P = Relative.First A M N a v u
    module Q = Relative.Second A M N w b u
    module R = Connect.Right A M N a v u
    module F = First.At A M N a v u
    module S = Second.At A M N w b u
    module I = Interchange.At F.X F.Y C.C₀ C.μ₀₀
    module E = Ext.At (Mapping.Mapping A M) (Mapping.Mapping A N)
      (Mapping.Mapping A (M + N)) w v u u ≤-refl

  orientation : Q.pairing ≡ Inverse.inverse-loop C.TargetLayer.Layer ∘∙ P.pairing
  orientation = E.maps Q.pairing (Inverse.inverse-loop C.TargetLayer.Layer ∘∙ P.pairing)
    (⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ p q →
      cong (λ h → fst h (inr (p , q))) S.double-connect
      ∙ cong (fst (Ω→ R.target-connect))
        (cong (λ h → fst h (inr (p , q))) I.interchange)
      ∙ sym (cong (λ h → fst h (fst F.double-loop (inr (p , q))))
        (Inverse.inverse-natural R.target-connect))
      ∙ cong (fst (Inverse.inverse-loop C.TargetLayer.Layer))
        (sym (cong (λ h → fst h (inr (p , q))) F.double-connect)))

  first-from-second : P.pairing ≡ Inverse.inverse-loop C.TargetLayer.Layer ∘∙ Q.pairing
  first-from-second = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z →
    sym (cong (fst (Inverse.inverse-loop C.TargetLayer.Layer))
      (cong (λ h → fst h z) orientation)))
