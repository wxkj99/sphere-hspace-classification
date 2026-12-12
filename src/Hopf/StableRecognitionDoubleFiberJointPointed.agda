{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDoubleFiberJointPointed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedFiberSquareProjection as Projection
import Hopf.StableRecognitionDoubleFiberJointProjection as Joint

-- The two null paths have one common vertex.  The basepoint equality
-- of the left null path is the actual row-map projection theorem.
map : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  → Square.On.total-fiber S →∙ Joint.joint S
fst (map S) = Joint.coordinate S
snd (map {A = A} S) i = pt A , snd (Square.PointedSquare.top S) ,
  Projection.On.row-point-first S i
