{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadFirstConnect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Hopf.StableRecognitionRawFiberSquares as Raw
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionSmashFirstStageNormalized as Normalize
import Hopf.StableRecognitionSmashFiberPointedNormalForm as NormalForm
import Hopf.StableRecognitionSmashLoopFirst as LoopFirst
import Hopf.StableRecognitionBorelTransposeEvaluation as Evaluation
import Hopf.StableRecognitionWhiteheadFirstStagePost as Post
import Hopf.StableRecognitionWhiteheadLongRelativePairing as Original
import Hopf.StableRecognitionWhiteheadOneFiberLow as Low
import Hopf.StableRecognitionWhiteheadOneSidedRelative as OneSided
import Hopf.StableRecognitionWhiteheadConnectExtensionality as Extensionality

-- Actual assembly from the two specified generator-composition
-- faces to the original relative product's connecting-input law.
-- Those two faces are still explicit inputs in WithFaces; all source
-- point cells, target transports, and connectivity bounds are supplied.
module At (A : Type) (M N a v u : ℕ) where
  private
    b = suc v
    t = suc u
    module O = Original.At A M N a b t
    module C = O.C
    module L = Low.At A M N a v u
    module P = OneSided.First A M N a v u
    module F = Normalize.At L.Upper (C.P.Right.space∙ (t + b))
      (typ L.Lower) (typ (C.P.Right.space∙ b)) (fst C.i) (fst C.j)
    module T = Post.At A M N a v u
    module E = Evaluation.Smash L.Lower L.Layer L.Target L.low
    module Loop = LoopFirst.At L.Lower L.Layer L.Target L.low
    module Strict = Boundary.Strict (typ L.Upper) (typ L.Lower) (pt L.Upper) (fst L.arrow)
    module Ext = Extensionality.At (Mapping.Mapping A M) (Mapping.Mapping A N)
      (Mapping.Mapping A (M + N)) a v u

  RestrictFaces ExtendFaces : Type
  RestrictFaces = (x : typ F.LeftFiber) (y : typ F.RightFiber) → F.RestrictFace x y
  ExtendFaces = (x : typ F.LeftFiber) (y : typ F.RightFiber) → F.ExtendFace x y

  module WithFaces (restrict-faces : RestrictFaces) (extend-faces : ExtendFaces) where
    private
      module K = NormalForm.At L.arrow F.bottom F.pre-source F.coordinates
        (λ x y → F.pre-value x y (restrict-faces x y) (extend-faces x y))

      low-alignment : (y : typ L.Layer)
        → T.lower-map ∘∙ Raw.Data.lower (F.coordinates y) ≡ E.fixed-right y
      low-alignment y = →∙Homogeneous≡ C.TargetLayer.homogeneous
        (funExt λ x → T.low-value x y)

    basic-value : (p : typ (Ω L.Lower)) (y : typ L.Layer)
      → fst O.relative-pairing (inr (fst (Boundary.basic L.arrow) p , y))
        ≡ fst Loop.loop-first (inr (p , y))
    basic-value p y = cong (λ h → fst h (inr (fst (Boundary.basic L.arrow) p , y))) T.original
      ∙ cong (fst T.post) (K.connect-value p y)
      ∙ T.basic-value (fst (Ω→ (Raw.Data.lower (F.coordinates y))) p)
      ∙ sym (cong (λ h → fst h p) (Ω→∘∙ T.lower-map (Raw.Data.lower (F.coordinates y))))
      ∙ cong (λ h → fst (Ω→ h) p) (low-alignment y)
      ∙ sym (E.value 1 y p)

    simple-value : (p : typ (Ω L.Lower)) (y : typ L.Layer)
      → fst O.relative-pairing (inr (fst P.connect p , y))
        ≡ fst Loop.loop-first (inr (p , y))
    simple-value p y = cong (λ h → fst O.relative-pairing (inr (fst h p , y)))
        (sym Strict.basic-normalization)
      ∙ basic-value p y

    connect-input : O.relative-pairing ∘∙ (P.connect ⋀→∙ idfun∙ L.Layer)
      ≡ Loop.loop-first
    connect-input = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) simple-value

    comparison : O.relative-pairing ≡ P.pairing
    comparison = Ext.maps O.relative-pairing P.pairing
      (connect-input ∙ sym P.connect-input)
