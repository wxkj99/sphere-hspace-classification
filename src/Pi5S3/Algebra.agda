{-

The purely algebraic step of Theorem 2:

Given an exact sequence of groups

     f₁      f₂      f₃      f₄      f₅
  A ───→ B ───→ G ───→ C ───→ D ───→ E ───→ 0

with A ≅ B ≅ E ≅ ℤ/2 and C ≅ D ≅ ℤ, we have G ≅ ℤ/(2 - d(1)) where
d : ℤ/2 → ℤ/2 is f₁ transported along the isomorphisms.

Proof sketch (paper): f₅ surjective, so ker f₅ = 2ℤ = im f₄, so f₄ ≠ 0,
so f₄ is injective (ℤ torsion free), so f₃ = 0, so f₂ is surjective and
G ≅ B / im f₁ ≅ ℤ/2 / im d.

Note: Aut(ℤ/2) is trivial, so d(1) does not depend on the choice of the
isomorphisms A ≅ ℤ/2 and B ≅ ℤ/2.

The proof is in Pi5S3.Proofs.Algebra (fiveTermLemma-proof).

-}
module Pi5S3.Algebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; predℕ ; _+_ ; _·_ ; _∸_)
open import Cubical.Data.Fin.Base using (fone)

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact
open import Cubical.Algebra.Group.Instances.Int
open import Cubical.Algebra.Group.Instances.IntMod

module _ {A B G C D E : Group₀}
         (f₁ : GroupHom A B) (f₂ : GroupHom B G) (f₃ : GroupHom G C)
         (f₄ : GroupHom C D) (f₅ : GroupHom D E)
         (eA : GroupEquiv A (ℤGroup/ 2)) (eB : GroupEquiv B (ℤGroup/ 2)) where

  -- d(1) ∈ {0, 1}, read as a natural number
  d₁ : ℕ
  d₁ = fst (fst (fst eB) (fst f₁ (invEq (fst eA) fone)))

  record ExactData : Type where
    field
      ex₁₂ : IsExact f₁ f₂
      ex₂₃ : IsExact f₂ f₃
      ex₃₄ : IsExact f₃ f₄
      ex₄₅ : IsExact f₄ f₅
      surj₅ : isSurjective f₅
      eC : GroupEquiv C ℤGroup
      eD : GroupEquiv D ℤGroup
      eE : GroupEquiv E (ℤGroup/ 2)
