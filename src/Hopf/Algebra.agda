{-# OPTIONS --safe #-}
module Hopf.Algebra where

open import Hopf.Dimensions public using (pow2)
open import Cubical.Foundations.Prelude hiding (J; empty)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +-zero; +-assoc; +-suc; +∸; inj-+m; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool.Base using (Bool; true; false; _⊕_)
open import Cubical.Data.Sigma using (Σ; _,_; _×_)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.HITs.SetQuotients as Q
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

-- The presentation and decomposable words are independent of Theorems A and B.
open import Hopf.AdemPresentation public
open import Hopf.FinitePresentation as FP using ()

-- Constructive enumeration, stronger than truncated finiteness, supplied by
-- the finite presentation and its finite closure.
finiteOp : (n : ℕ) → isFinOrd (Op n)
finiteOp = FP.finiteOp

-- Algebra-facing interfaces for A and A'. The topology module supplies
-- H m r = H^(m+r)(K_m) and ρ m r = evaluation on the fundamental class.
module Recognition (H : ℕ → ℕ → Type) (ρ : (m r : ℕ) → Op r → H m r) where
  A A′ : Type
  A  = (m r : ℕ) → 1 ≤ m → r < m → isEquiv (ρ m r)
  A′ = (m r : ℕ) → 1 ≤ m → r < m → (θ : H m r) → ∥ Σ (Op r) (λ a → ρ m r a ≡ θ) ∥₁

open import Hopf.CycleModule public using (L; boundary; Cycle; cycleDegree; NormalizedFamily; cycles; leading)

open import Hopf.NormalizedCycles public using (normalizedCycles)

z : (i j : ℕ) → i ≤ j → ¬ (j ≡ suc i) → Cycle j (pow2 i + pow2 j)
z = cycles normalizedCycles

open import Hopf.RelationDefinitions public
import Hopf.RelationRows as R
import Hopf.RelationDual as D
import Hopf.SquareOneExactness as SqOne
import Hopf.SquareTwo as SqTwo
import Hopf.MilnorDualExactness as Milnor

-- Finite polynomial dual coordinates and a finite gradient primitive give
-- right multiplication exactness for every row at least two.  The lower
-- rows use the explicit Sq¹ and Sq² contractions.
private
  dual-exact : (k : ℕ) → 3 ≤ k → (j : ℕ) → suc (suc j) < k → D.Slice k (suc (suc j))
  dual-exact k high j small = Milnor.slice k j

-- Finite separation converts a mere dual witness to actual
-- homogeneous right-ideal coefficients, without a choice principle.
opaque
  right-exact : (k : ℕ) → 3 ≤ k → R.Colon k
  right-exact k high zero h = SqOne.right-exact k
  right-exact k high (suc zero) h = SqTwo.right-exact k
  right-exact k high (suc (suc j)) h = D.Finite.slice-right-exact finiteOp k (suc (suc j)) (dual-exact k high j h)

opaque
  theoremB : B
  theoremB = R.derive right-exact

coefficients : (k : ℕ) → 3 ≤ k → (t : J k) → Op (bDegree k t)
coefficients k h = coeff (theoremB normalizedCycles k h)
