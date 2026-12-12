{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadHomogeneous where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.Truncation as Tr
import Hopf.BoundedKunnethConnectivity as Connectivity
import Hopf.StableRecognitionWhiteheadTower as Tower

-- Homogeneity is carried through the actual truncation fiber.  The
-- second path moves its target along the supplied fiber coordinate;
-- it does not choose a lift or discard that coordinate.
cover : (n : ℕ) (Y : Pointed₀) → isHomogeneous Y
  → isHomogeneous (Connectivity.Cover.space n Y)
cover n Y homogeneous (y , p) =
  cong (Connectivity.Cover.space n) (homogeneous y)
  ∙ λ i → fiber (Tr.∣_∣ₕ {n = n}) (p i) , (y , λ j → p (i ∧ j))

tower : (Y : Pointed₀) → isHomogeneous Y
  → (a : ℕ) → isHomogeneous (Tower.At.space∙ Y a)
tower Y homogeneous a = cover (suc a) Y homogeneous
