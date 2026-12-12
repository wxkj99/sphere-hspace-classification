{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOneFiberLow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; SmashAdjIso)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionSmashFiberStrength as Strength
import Hopf.StableRecognitionWhiteheadHighMapping as High

-- This is the original μ₀₁/e₀₁ face followed by the original strength.
-- The resulting actual pointed map is the low-end datum for taking
-- the first variable's relative fiber.
module At (A : Type) (M N a v u : ℕ) where
  private
    b = suc v
    t = suc u
    module C = Cube.At A M N a b t
    module R = Strength.Right (C.P.Left.space∙ a) (C.P.Right.space∙ (t + b))
      (typ (C.P.Right.space∙ b)) (fst C.j)
    module H = High.Right (Mapping.Mapping A M) (Mapping.Mapping A N)
      (Mapping.Mapping A (M + N)) a v u

  Upper Lower Layer Target : Pointed₀
  Upper = C.P.Left.space∙ (t + a)
  Lower = C.P.Left.space∙ a
  Layer = fiber∙ C.j
  Target = fiber∙ C.s

  arrow : Upper →∙ Lower
  arrow = C.i

  low : Lower ⋀∙ Layer →∙ Target
  low = C.Actual.lower-map ∘∙ R.map

  contractible : isContr (Upper ⋀∙ Layer →∙ Target)
  contractible = H.contractible

  curried-low : Lower →∙ (Layer →∙ Target ∙)
  curried-low = Iso.fun SmashAdjIso low

  constant : Upper →∙ (Layer →∙ Target ∙)
  constant = (λ _ → (λ _ → pt Target) , refl) , refl

  curried-null : curried-low ∘∙ arrow ≡ constant
  curried-null = H.curried-null (curried-low ∘∙ arrow)

  curried-null-unique : isContr (curried-low ∘∙ arrow ≡ constant)
  curried-null-unique = H.curried-null-unique (curried-low ∘∙ arrow)

  -- This equality retains the entire output fiber coordinate, not
  -- merely its projection to the upper cover.
  generator : (x : typ Lower) (y : typ Layer)
    → fst low (inr (x , y))
      ≡ fst C.Actual.lower-map
        (inr (x , fst y) ,
         cong (λ w → inr (x , w)) (snd y) ∙ sym (push (inl x)))
  generator x y = cong (fst C.Actual.lower-map) (R.generator x y)

-- The other face gives a distinct low map for the second-variable
-- construction.  No agreement or orientation between the two relative
-- constructions is inferred from having supplied both low maps.
module Second (A : Type) (M N w b u : ℕ) where
  private
    a = suc w
    t = suc u
    module C = Cube.At A M N a b t
    module L = Strength.Left (C.P.Left.space∙ (t + a)) (C.P.Right.space∙ b)
      (typ (C.P.Left.space∙ a)) (fst C.i)
    module H = High.Left (Mapping.Mapping A M) (Mapping.Mapping A N)
      (Mapping.Mapping A (M + N)) w b u

  Upper Lower Layer Target : Pointed₀
  Upper = C.P.Right.space∙ (t + b)
  Lower = C.P.Right.space∙ b
  Layer = fiber∙ C.i
  Target = fiber∙ C.s

  arrow : Upper →∙ Lower
  arrow = C.j

  face-square : Square.PointedSquare C.V.Domain C.P.Domain C.C₁ C.C₀
  Square.PointedSquare.top face-square = C.α
  Square.PointedSquare.bottom face-square = C.s
  Square.PointedSquare.left face-square = C.μ₁₀
  Square.PointedSquare.right face-square = C.μ₀₀
  Square.PointedSquare.commutes face-square = C.e₁₀

  low : Layer ⋀∙ Lower →∙ Target
  low = Square.On.row-map face-square ∘∙ L.map

  contractible : isContr (Layer ⋀∙ Upper →∙ Target)
  contractible = H.contractible

  homogeneous : isHomogeneous Target
  homogeneous = C.TargetLayer.homogeneous

  generator : (x : typ Layer) (y : typ Lower)
    → fst low (inr (x , y))
      ≡ fst (Square.On.row-map face-square)
        (inr (fst x , y) ,
         cong (λ w → inr (w , y)) (snd x) ∙ sym (push (inr y)))
  generator x y = cong (fst (Square.On.row-map face-square)) (L.generator x y)
