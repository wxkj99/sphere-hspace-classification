{-# OPTIONS --safe --lossy-unification #-}
module Hopf.GeometricSquareClass where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; +-comm)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order using (≤-refl)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import LW.CohBase using (H; cupH; SqH; SqH-top)
open import LW.AdemAlgebra using (degree-loop)
open import Hopf.LocalSquares using (pointedSquare)
open import Hopf.GeometricAdemExtension using (zeroH)
open import Hopf.GeometricAdemExpansion using (square; square-in)

opaque
  null-class : ∀ {W : Type} m r (f : W → EM ℤ/2 m)
    → ((w : W) → fst (pointedSquare r m) (f w) ≡ 0ₖ {G = ℤ/2} (m + r))
    → square m r ST.∣ f ∣₂ ≡ zeroH (m + r)
  null-class m r f null = cong ST.∣_∣₂ (funExt null)

  top-three : ∀ {W : Type} (u : H 3 W) → square 3 3 u ≡ cupH 3 3 u u
  top-three {W} u = square-in 3 3 ≤-refl u
    ∙ degree-loop (λ d → H d W) 6 (+'≡+ 3 3 ∙ +-comm 3 3) (SqH 3 3 ≤-refl u)
    ∙ SqH-top 3 u
