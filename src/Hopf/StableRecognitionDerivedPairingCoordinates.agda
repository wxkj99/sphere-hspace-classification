{-# OPTIONS --safe #-}
module Hopf.StableRecognitionDerivedPairingCoordinates where

-- The actual raw relative product adds the two physical bidegrees.
-- Both target equations are obtained by adding the displayed source
-- equations; no subtraction, range guess, or extra positivity is used.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionDerivedIndices

private
  stage-shuffle : (a b t q r : ℕ)
    → ((a + b + t) + t) + (q + r)
      ≡ ((a + t) + q) + ((b + t) + r)
  stage-shuffle a b t q r = solveℕ!

  degree-shuffle : (k l s p q r u : ℕ)
    → ((k + l + s + 3) + s) + ((p + r) + (q + u) + 3)
      ≡ ((k + s) + (p + q + 3)) + ((l + s) + (r + u + 3))
  degree-shuffle k l s p q r u = solveℕ!

product-coordinates : ∀ {M N s p q r u}
  → Coordinates M s p q → Coordinates N s r u
  → Coordinates (M + N) s (p + r) (q + u)
product-coordinates {s = s} c d .Coordinates.a = Coordinates.a c + Coordinates.a d + triangle s
product-coordinates {s = s} c d .Coordinates.k = Coordinates.k c + Coordinates.k d + s + 3
product-coordinates {s = s} {q = q} {u = u} c d .Coordinates.stage =
  stage-shuffle (Coordinates.a c) (Coordinates.a d) (triangle s) q u
  ∙ cong₂ _+_ (Coordinates.stage c) (Coordinates.stage d)
product-coordinates {s = s} {p} {q} {r} {u} c d .Coordinates.degree =
  degree-shuffle (Coordinates.k c) (Coordinates.k d) s p q r u
  ∙ cong₂ _+_ (Coordinates.degree c) (Coordinates.degree d)
