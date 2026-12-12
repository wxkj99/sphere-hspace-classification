{-

The new Brunerie number.

The abstract number is d(1), where d : ℤ/2 ≅ π₅(S⁴) → π₄(F) ≅ ℤ/2 comes
from the exact sequence (Pi5S3.Sequence). By unfolding, the paper shows

  d(1) = ϕ(2η ∘ Ση) = ϕ([id_S², id_S²] ∘ Ση)

where ϕ : π₄(S²) ≅ ℤ/2. The right hand side is "easy to implement" and
is the number one would like to normalise.

STATUS:
  brunerie₅≡0, d₁≡0 and d-formula are proved (Pi5S3.Proofs.Number):
  precomposition with a suspension is a homomorphism, [id,id] = 2k in
  π₃(S²) and π₄(S²) is 2-torsion, so W ∘ Σh = 0; d(1) = 0 because every
  element of π₅(S⁴) lifts along pinch_*.
  Normalising brunerie₅ is still open (milestone 1): ϕ goes through the
  inverse of η_* and is not expected to compute.

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Number where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; predℕ ; _+_ ; _·_ ; _∸_)

open import Cubical.HITs.SetTruncation
open import Cubical.Data.Fin.Base using (fone)

open import Cubical.Homotopy.Group.Base hiding (π)

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod
import Cubical.Homotopy.Group.Pi4S3.Summary

open import Pi5S3.Base
open import Pi5S3.Instance
open import Pi5S3.Algebra using () renaming (d₁ to d₁-of)
open import Pi5S3.Sequence
import Pi5S3.Proofs.Number as N

open GroupStr using (1g)

-- d(1) as it comes out of the exact sequence
d₁ : ℕ
d₁ = d₁-of f₁ f₂ f₃ f₄ f₅ π₅S⁴≅ℤ/2 π₄F≅ℤ/2

-- ϕ : π₄(S²) ≅ ℤ/2
ϕ : GroupEquiv (π 4 (𝕊 2)) (ℤGroup/ 2)
ϕ = π₄S²≅ℤ/2

-- The new Brunerie number: ϕ([id,id] ∘ Ση) ∈ {0, 1}
brunerie₅ : ℕ
brunerie₅ = fst (fst (fst ϕ) ∣ W ∘∙ Ση ∣₂)

-- Proofs.Number: precomposition with a suspension is a homomorphism,
-- W = 2k in π₃(S²) and π₄(S²) is 2-torsion, so W ∘ Σh = 0 for all h.
brunerie₅≡0 : brunerie₅ ≡ 0
brunerie₅≡0 = N.brunerie-gen ϕ (GroupEquiv→GroupHom ϕ)

f₁-trivial : (y : π' 5 (𝕊 4)) → fst f₁ y ≡ 1g (snd (π 4 F))
f₁-trivial = N.f₁-trivial ϕ

-- d(1) = 0: every element of π₅(S⁴) lifts along pinch_*, so f₁ is trivial
d₁≡0 : d₁ ≡ 0
d₁≡0 = cong (λ z → fst (fst (fst π₄F≅ℤ/2) z)) (f₁-trivial _)
     ∙ cong fst (IsGroupHom.pres1 (snd π₄F≅ℤ/2))

-- [Formula] d(1) = ϕ(2η ∘ Ση)
d-formula : d₁ ≡ brunerie₅
d-formula = d₁≡0 ∙ sym brunerie₅≡0
