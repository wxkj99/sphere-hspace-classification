{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}
-- Closing module: discharges P3 (HopfCubeSusp). P1 (HopfOne) and
-- P2 (TwoM₄NonNull) are still parameters until their modules finish.
module Sphere.EndgameClosed where

open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Reduction.Associativity using (TotalAssoc)
open import Sphere.Endgame
  using (HopfOne ; WhiteheadSquareNotEven ; assoc-from-S)
open import Sphere.MooreAlgebra using (TwoM₄NonNull)
open import Sphere.HopfCubeSusp using (HopfCube-desusp)
import Sphere.HopfOne as H1

assoc-from-S′ : HopfOne → TwoM₄NonNull → WhiteheadSquareNotEven → ∥ TotalAssoc ∥₁
assoc-from-S′ p1 p2 = assoc-from-S p1 p2 HopfCube-desusp

-- P1 discharged by Sphere.HopfOne (its ν₄∙ is definitionally Endgame's).
assoc-from-S″ : TwoM₄NonNull → WhiteheadSquareNotEven → ∥ TotalAssoc ∥₁
assoc-from-S″ = assoc-from-S′ H1.HopfOne

-- P2 discharged by Sphere.MooreFinal. The only remaining hypothesis is (S).
open import Sphere.MooreFinal using (twoM₄-nonnull)

assoc-from-WhiteheadSquareNotEven : WhiteheadSquareNotEven → ∥ TotalAssoc ∥₁
assoc-from-WhiteheadSquareNotEven = assoc-from-S″ twoM₄-nonnull

-- (S) from any Steenrod-square family satisfying SqAxioms (Sphere.WhiteheadSquare).
open import Sphere.WhiteheadSquareAxioms using (SqAxioms)
open import Sphere.WhiteheadSquare using (WhiteheadSquare-from-A5)

assoc-from-SqAxioms : SqAxioms → ∥ TotalAssoc ∥₁
assoc-from-SqAxioms ax = assoc-from-WhiteheadSquareNotEven (WhiteheadSquare-from-A5 ax)
