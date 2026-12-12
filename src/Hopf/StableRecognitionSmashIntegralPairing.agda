{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashIntegralPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Group using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso)
open import Cubical.Algebra.Group.MorphismProperties
  using (idGroupIso; compGroupIso; invGroupIso; GroupIso→GroupHom; compGroupHom)
open import Cubical.Algebra.AbGroup using (AbGroup; Group→AbGroup)
open import Cubical.Algebra.Module using (LeftModule; LeftModuleHom)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base
  using (πGr; π-comm; π'Gr≅πGr; GrIso-πΩ-π)
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionSmashHomotopyPairing as Raw
import Hopf.StableRecognitionIntegralModules as Integral
open import Hopf.StableRecognitionBilinear using (Bilinear)

-- The actual finite loop-removal GroupIso.  Its recursion specifies the
-- order of the loop coordinates instead of identifying dimensions only.
loop-coordinate : (Z : Pointed₀) (k m : ℕ)
  → GroupIso (πGr (suc m) ((Ω^ k) Z)) (πGr (suc (Height.height k m)) Z)
loop-coordinate Z zero m = idGroupIso
loop-coordinate Z (suc k) m = compGroupIso (GrIso-πΩ-π (suc m))
  (loop-coordinate Z k (suc m))

π-module : (X : Pointed₀) (n : ℕ) → LeftModule Integral.ℤRing ℓ-zero
π-module X n = Integral.integral (Group→AbGroup (πGr (suc n) X) (π-comm n))

module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) (n m : ℕ) where
  module R = Raw.At X Y Z μ n m

  degree : ℕ
  degree = Height.height (suc (suc n)) m

  source-coordinate : GroupHom (πGr (suc m) Y) R.Second
  source-coordinate = GroupIso→GroupHom (invGroupIso (π'Gr≅πGr (suc m) Y))

  target-coordinate : GroupIso R.Target (πGr (suc degree) Z)
  target-coordinate = compGroupIso
    (π'Gr≅πGr (suc m) ((Ω^ (suc (suc n))) Z))
    (loop-coordinate Z (suc (suc n)) m)

  target-map : GroupHom R.Target (πGr (suc degree) Z)
  target-map = GroupIso→GroupHom target-coordinate

  product : fst (π-module X n) → fst (π-module Y m) → fst (π-module Z degree)
  product x y = fst target-map (R.product x (fst source-coordinate y))

  left : fst (π-module Y m) → LeftModuleHom (π-module X n) (π-module Z degree)
  left y = Integral.linear
    (compGroupHom (R.left (fst source-coordinate y)) target-map)

  right : fst (π-module X n) → LeftModuleHom (π-module Y m) (π-module Z degree)
  right x = Integral.linear
    (compGroupHom source-coordinate (compGroupHom (R.right x) target-map))

  -- This is an actual integral bilinear product for every pointed smash
  -- map.  No exponent-two assumption occurs for these homotopy groups.
  bilinear : Bilinear (π-module X n) (π-module Y m) (π-module Z degree)
  Bilinear.value bilinear = product
  Bilinear.left bilinear y = snd (left y)
  Bilinear.right bilinear x = snd (right x)
