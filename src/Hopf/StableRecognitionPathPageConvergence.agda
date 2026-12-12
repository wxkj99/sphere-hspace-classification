{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPathPageConvergence where

-- Finite convergence for the actual path fibration, now in physical
-- (p,q) coordinates. Contractibility of its total space is proved by
-- the singleton contraction, not taken as a page-level hypothesis.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
import Hopf.StableRecognitionPathFibration as PathFibration
import Hopf.StableRecognitionDerivedTowerVanishing as Vanishing
open import Hopf.StableRecognitionDerivedIndices
open import Hopf.StableRecognitionDerivedCoordinates

module At (B : Pointed₀) (D : ℕ) where
  module Path = PathFibration.At B
  module S = Vanishing.Sections (typ B) Path.Fiber (offset D)

  stable : (s p q : ℕ) (c : Coordinates (offset D) s p q)
    → p ≤ s → q ≤ s → zero < p + q
    → isContr (fst (S.P.E s (Coordinates.a c) (Coordinates.k c)))
  stable s p q c column height positive = by-degree (p + q) refl positive
    where
    by-degree : (n : ℕ) → n ≡ p + q → zero < n
      → isContr (fst (S.P.E s (Coordinates.a c) (Coordinates.k c)))
    by-degree zero position pos = Empty.rec (¬-<-zero pos)
    by-degree (suc n) position pos = S.stable-positive Path.total-contractible
      s (Coordinates.a c) (Coordinates.k c) n
      (j-source-low c column)
      (cong (λ n → suc (suc (homotopy-index s (suc (Coordinates.k c)))) + n) position
        ∙ j-source-degree c)
      (k-target-high c height)

  -- Offset D denotes the actual page E_(D+2), which suffices uniformly
  -- on total degree <= D. The D+2 collar was proved separately.
  stable-triangle : (p q : ℕ) → p + q ≤ D → zero < p + q
    → isContr (fst (S.P.E D (stage-index D D p q) (loop-index D D p q)))
  stable-triangle p q total positive = stable D p q
    (selected D D p q (≤-suc (≤-suc ≤-refl)) (≤-suc (≤-suc total)))
    (≤-+-transʳ total) (≤-+-transˡ total) positive
