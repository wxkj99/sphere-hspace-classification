{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionPointedFiberRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
import Hopf.StableRecognitionPointedFiberSquare as Square

-- This interface requires the full pointed compatibility on row fibers.
-- It does not assert that four edge squares alone determine a cube.
module RowMap {A B C D A' B' C' D' : Pointed₀}
  (S : Square.PointedSquare A B C D)
  (T : Square.PointedSquare A' B' C' D')
  (upper : fiber∙ (Square.PointedSquare.top S)
    →∙ fiber∙ (Square.PointedSquare.top T))
  (lower : fiber∙ (Square.PointedSquare.bottom S)
    →∙ fiber∙ (Square.PointedSquare.bottom T))
  (commutes : Square.On.row-map T ∘∙ upper
    ≡ lower ∘∙ Square.On.row-map S) where

  square : Square.PointedSquare
    (fiber∙ (Square.PointedSquare.top S))
    (fiber∙ (Square.PointedSquare.bottom S))
    (fiber∙ (Square.PointedSquare.top T))
    (fiber∙ (Square.PointedSquare.bottom T))
  Square.PointedSquare.top square = Square.On.row-map S
  Square.PointedSquare.bottom square = Square.On.row-map T
  Square.PointedSquare.left square = upper
  Square.PointedSquare.right square = lower
  Square.PointedSquare.commutes square = commutes

  map : Square.On.total-fiber S →∙ Square.On.total-fiber T
  map = Square.On.row-map square

  value : (x : typ (fiber∙ (Square.PointedSquare.top S)))
    (p : fst (Square.On.row-map S) x
      ≡ pt (fiber∙ (Square.PointedSquare.bottom S)))
    → fst map (x , p)
      ≡ (fst upper x ,
        Square.On.homotopy square x ∙ (cong (fst lower) p ∙ snd lower))
  value = Square.On.row-value square
