{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionFiniteMonomials where

-- Pure finite monomial enumeration, independent of Eilenberg-Mac Lane
-- coefficient transport and of the recognition theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ; discreteℕ)
open import Cubical.Data.Nat.Order using (_<_; _≤_)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.SumFin.Properties using (SumFin2≃Bool)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΠ; isFinOrdΣ)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
open import Hopf.StableRecognitionIndices using (Mon)
import Hopf.StableRecognitionFiniteGenerators as Generators
import Hopf.StableRecognitionBorelDyadic as Dyadic

module Finite (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  module B = Dyadic.At m positive Q

  opaque
    finite-index : isFinOrd B.Index
    finite-index = Generators.Successor.finite-dyadic-indices m positive (suc Q)

    finite-choices : isFinOrd B.Choices
    finite-choices = isFinOrdΠ B.Index finite-index (λ _ → Bool)
      (λ _ → 2 , invEquiv SumFin2≃Bool)

    finite-homogeneous : (q : ℕ) → isFinOrd (B.Homogeneous q)
    finite-homogeneous q = isFinOrdΣ B.Choices finite-choices
      (λ c → B.degree c ≡ q)
      (λ c → DecProp→isFinOrd
        (((B.degree c ≡ q) , isSetℕ _ _) , discreteℕ (B.degree c) q))

    -- Finiteness is constructed from the explicit bounded dyadic indices.
    -- It is independent of the unknown cohomology and of recognition.
    finite-monomials : (q : ℕ) → q ≤ Q → isFinOrd (Mon m q)
    finite-monomials q bound = EquivPresIsFinOrd
      (isoToEquiv (invIso (B.monomial-dyadic-iso q bound))) (finite-homogeneous q)

