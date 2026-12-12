{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadLongRelativePairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRelativeSmashSource as Source
import Hopf.StableRecognitionRelativeSmashPairing as Assembly
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube

-- The same actual source construction works for every finite length.
-- It uses no adjacent-layer EM recognition and no Set assertion about
-- maps out of long layers.
module At (A : Type) (M N a b t : ℕ) where
  module C = Cube.At A M N a b t
  module S = Source.At (C.P.Left.space∙ (t + a)) (C.P.Right.space∙ (t + b))
    (typ (C.P.Left.space∙ a)) (typ (C.P.Right.space∙ b)) (fst C.i) (fst C.j)

  interchange-agrees : (z : typ C.U.Domain)
    → S.Q.interchange z ≡ sym (C.input-interchange z)
  interchange-agrees (inl _) = refl
  interchange-agrees (inr _) = refl
  interchange-agrees (push (inl _) _) = refl
  interchange-agrees (push (inr _) _) = refl
  interchange-agrees (push (push _ _) _) = refl

  commutes-agrees : Square.PointedSquare.commutes S.Q.square ≡ sym C.δ
  fst (commutes-agrees r k) z = interchange-agrees z r k
  snd (commutes-agrees r k) = refl ∙ refl

  module Assemble = Assembly.At.WithInterchange
    (C.P.Left.space∙ (t + a)) (C.P.Right.space∙ (t + b))
    (typ (C.P.Left.space∙ a)) (typ (C.P.Right.space∙ b))
    (fst C.i) (fst C.j) C.δ commutes-agrees

  source-squares : S.Q.square ≡ C.Faces.source
  source-squares = Assemble.squares

  source-comparison : Square.On.total-fiber S.Q.square
    ≃∙ Square.On.total-fiber C.Faces.source
  source-comparison = Assemble.comparison

  -- The explicit point corrections are part of the chosen pairing.
  -- Compatibility between different lengths and the signed standard
  -- boundary identity have not been inferred from this existence map.
  relative-pairing : (fiber∙ C.i ⋀∙ fiber∙ C.j) →∙ Ω (fiber∙ C.s)
  relative-pairing = Assemble.assemble C.relative-target
