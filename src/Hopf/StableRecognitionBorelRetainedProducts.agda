{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelRetainedProducts where

-- Finite product propagation consumes only the actual binary cycle
-- pairings and their specified next-page squares at the nodes used.
-- No multiplication outside those nodes, or unbounded fixed-offset
-- spectral sequence, is presumed.  Each resulting cycle is computed.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionHomologyPairing

module Over {ℓ : Level} (R : Ring ℓ) where
  data ProductTree : (W : Window {R = R}) (N : LeftModule R ℓ)
    → LinearIso (Homology.H-module W) N → Type (ℓ-suc ℓ) where
    atom : {W : Window {R = R}} {N : LeftModule R ℓ}
      {e : LinearIso (Homology.H-module W) N}
      (z : Homology.Cycles.H₁ W) (value : fst N)
      → value ≡ fst (LinearIso.forward e) (Homology.cycle-class W z)
      → ProductTree W N e
    multiply : {W V T : Window {R = R}} {A B C : LeftModule R ℓ}
      {e : LinearIso (Homology.H-module W) A}
      {f : LinearIso (Homology.H-module V) B}
      {g : LinearIso (Homology.H-module T) C}
      (pairing : CyclePairing W V T) (next : Bilinear A B C)
      → ((x : Homology.H W) (y : Homology.H V)
        → Bilinear.value next (fst (LinearIso.forward e) x) (fst (LinearIso.forward f) y)
          ≡ fst (LinearIso.forward g) (Induced.product pairing x y))
      → ProductTree W A e → ProductTree V B f → ProductTree T C g

  cycle : {W : Window {R = R}} {N : LeftModule R ℓ}
    {e : LinearIso (Homology.H-module W) N} → ProductTree W N e → Homology.Cycles.H₁ W
  cycle (atom z value equation) = z
  cycle (multiply pairing next square left right) =
    Bilinear.value (CyclePairing.cycles pairing) (cycle left) (cycle right)

  next-value : {W : Window {R = R}} {N : LeftModule R ℓ}
    {e : LinearIso (Homology.H-module W) N} → ProductTree W N e → fst N
  next-value (atom z value equation) = value
  next-value (multiply pairing next square left right) =
    Bilinear.value next (next-value left) (next-value right)

  propagate : {W : Window {R = R}} {N : LeftModule R ℓ}
    {e : LinearIso (Homology.H-module W) N} (tree : ProductTree W N e)
    → next-value tree ≡ fst (LinearIso.forward e) (Homology.cycle-class W (cycle tree))
  propagate (atom z value equation) = equation
  propagate (multiply {W = W} {V = V} {g = g} pairing next square left right) =
    cong₂ (Bilinear.value next) (propagate left) (propagate right)
      ∙ square (Homology.cycle-class W (cycle left)) (Homology.cycle-class V (cycle right))
      ∙ cong (fst (LinearIso.forward g)) (Induced.product-on-cycles pairing (cycle left) (cycle right))
