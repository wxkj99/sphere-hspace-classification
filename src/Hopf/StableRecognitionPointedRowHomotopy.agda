{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPointedRowHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Path using (compPathR→PathP)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedRowBasicNaturality as Basic

-- A homotopy of both vertical edges compares the actual row maps
-- precisely when its specified full face coherence is retained.
module At {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D)
  (u u' : A →∙ C) (v v' : B →∙ D)
  (e : g ∘∙ u ≡ v ∘∙ f) (e' : g ∘∙ u' ≡ v' ∘∙ f)
  (p : u ≡ u') (q : v ≡ v')
  (coherence : cong (g ∘∙_) p ≡ e ∙ cong (_∘∙ f) q ∙ sym e') where

  square-path : Basic.square f g u v e ≡ Basic.square f g u' v' e'
  Square.PointedSquare.top (square-path r) = f
  Square.PointedSquare.bottom (square-path r) = g
  Square.PointedSquare.left (square-path r) = p r
  Square.PointedSquare.right (square-path r) = q r
  Square.PointedSquare.commutes (square-path r) i = compPathR→PathP coherence i r

  row-path : Square.On.row-map (Basic.square f g u v e)
    ≡ Square.On.row-map (Basic.square f g u' v' e')
  row-path = cong Square.On.row-map square-path
