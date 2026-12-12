{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqProductInterchange where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Sphere.MooreSqProductLaws public
open import Sphere.MooreSqInterchangeGeneric using (square-interchange)

open PlusBis

opaque
  cup-assoc₁₁₁ : (u v w : EM ℤ/2 1)
    → Path (EM ℤ/2 3) (cup 2 1 (cup 1 1 u v) w) (cup 1 2 u (cup 1 1 v w))
  cup-assoc₁₁₁ u v w = cup-assoc-degree 1 1 1 u v w
    ∙ erase-EM-degree-loop 3 (+'-assoc 1 1 1) (cup 1 2 u (cup 1 1 v w))

  cup-assoc₂₁₁ : (b : EM ℤ/2 2) (u v : EM ℤ/2 1)
    → Path (EM ℤ/2 4) (cup 3 1 (cup 2 1 b u) v) (cup 2 2 b (cup 1 1 u v))
  cup-assoc₂₁₁ b u v = cup-assoc-degree 2 1 1 b u v
    ∙ erase-EM-degree-loop 4 (+'-assoc 2 1 1) (cup 2 2 b (cup 1 1 u v))

  cup-comm₁₁ : (u v : EM ℤ/2 1) → cup 1 1 u v ≡ cup 1 1 v u
  cup-comm₁₁ u v = cup-comm-degree 1 1 u v
    ∙ erase-EM-degree-loop 2 (+'-comm 1 1) (cup 1 1 v u)


opaque
  cup-square-interchange : (u v : EM ℤ/2 1)
    → Path (EM ℤ/2 4)
        (cup 2 2 (cup 1 1 u v) (cup 1 1 u v))
        (cup 2 2 (cup 1 1 u u) (cup 1 1 v v))
  cup-square-interchange = square-interchange
    (EM ℤ/2 1) (EM ℤ/2 2) (EM ℤ/2 3) (EM ℤ/2 4)
    (cup 1 1) (cup 1 2) (cup 2 1) (cup 2 2) (cup 3 1)
    cup-assoc₁₁₁ cup-assoc₂₁₁ cup-comm₁₁

