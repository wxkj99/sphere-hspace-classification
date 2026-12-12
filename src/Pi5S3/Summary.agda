{-

π₅(S³) ≅ ℤ/2ℤ, following

  T. Jack, A. Ljungström. "Yet another homotopy group, yet another
  Brunerie number". TYPES 2025.

Main results:
  Theorem 1 (Gray)       Pi5S3.Gray.Gray
  Theorem 2              π₅S³≅ℤ/[2-d₁]
  Corollary              π₅S³≅ℤ/2

All results are proved; the library is checked with --safe.
Where the proofs live:
  Theorem 1 (Gray)                     Pi5S3.Proofs.Gray{Descent,Approx,Paste,Product,Cofib,Main}
  algebraic lemma                      Pi5S3.Proofs.Algebra
  Freudenthal, η_*, π₄(S⁵∨S²), π₃(S⁴)   Pi5S3.Proofs.Easy
  [id,[id,id]] = 0, π₄(C₁) ≅ ℤ/2        Pi5S3.Proofs.Whitehead
  πₖ(C_[id,id]) ≅ πₖ₊₁(S³), k ≤ 4       Pi5S3.Proofs.Brunerie   (James construction)
  π₃(F) ≅ π₃(S²)                       Pi5S3.Proofs.Pi3F
  d(1) = 0 = brunerie₅                 Pi5S3.Proofs.Number

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Summary where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; predℕ ; _+_ ; _·_ ; _∸_)

open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod

open import Pi5S3.Base
open import Pi5S3.Gray
open import Pi5S3.Instance
open import Pi5S3.Proofs.Algebra using (fiveTermLemma-proof)
open import Pi5S3.Sequence
open import Pi5S3.Number

-- Theorem 2
π₅S³≅ℤ/[2-d₁] : GroupEquiv (π 5 (𝕊 3)) (ℤGroup/ (2 ∸ d₁))
π₅S³≅ℤ/[2-d₁] =
  compGroupEquiv (invGroupEquiv π₄C₀≅π₅S³)
    (fiveTermLemma-proof f₁ f₂ f₃ f₄ f₅ π₅S⁴≅ℤ/2 π₄F≅ℤ/2 exactData)

-- Theorem 2, with the Brunerie number in its computable form
π₅S³≅ℤ/[2-brunerie₅] : GroupEquiv (π 5 (𝕊 3)) (ℤGroup/ (2 ∸ brunerie₅))
π₅S³≅ℤ/[2-brunerie₅] =
  subst (λ n → GroupEquiv (π 5 (𝕊 3)) (ℤGroup/ (2 ∸ n))) d-formula π₅S³≅ℤ/[2-d₁]

-- Corollary
π₅S³≅ℤ/2 : GroupEquiv (π 5 (𝕊 3)) (ℤGroup/ 2)
π₅S³≅ℤ/2 =
  subst (λ n → GroupEquiv (π 5 (𝕊 3)) (ℤGroup/ (2 ∸ n))) brunerie₅≡0
    π₅S³≅ℤ/[2-brunerie₅]
