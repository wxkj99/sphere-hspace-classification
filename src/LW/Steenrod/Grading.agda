-- Upstream: aljungstrom/cubical, branch silly_steen (commit date 2026-10-07).
-- Source: Cubical/Cohomology/EilenbergMacLane/Steenrod/sum-temp2.agda
-- Adapted to our library version.
{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.Steenrod.Grading where

open import Topology hiding (fiber)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (⌣ₖ-commℤ/2)

⌣ₖ₂ : {n m : ℕ} → EM ℤ/2 n → EM ℤ/2 m → EM ℤ/2 (n +' m)
⌣ₖ₂ = _⌣ₖ_ {G'' = ℤ/2Ring}

-- Use the total space to compare products before fixing the degree path.
module Graded where
  G = Σ ℕ (EM ℤ/2)

  fiber : ∀ {a b : G} (p : fst a ≡ fst b) → a ≡ b
    → PathP (λ i → EM ℤ/2 (p i)) (snd a) (snd b)
  fiber p q = subst (λ r → PathP (λ i → EM ℤ/2 (r i)) _ _)
    (isSetℕ _ _ (cong fst q) p) (λ i → snd (q i))

  _·ₖ_ : G → G → G
  (n , x) ·ₖ (m , y) = (n +' m) , ⌣ₖ₂ x y

  assoc : ∀ a b c → a ·ₖ (b ·ₖ c) ≡ (a ·ₖ b) ·ₖ c
  assoc (n , x) (m , y) (l , z) = ΣPathP
    (+'-assoc n m l , toPathP (sym (assoc⌣ₖ {G'' = ℤ/2Ring} n m l x y z)))

  comm : ∀ a b → a ·ₖ b ≡ b ·ₖ a
  comm (n , x) (m , y) = ΣPathP
    (+'-comm n m , toPathP (sym (⌣ₖ-commℤ/2 m n y x)))
