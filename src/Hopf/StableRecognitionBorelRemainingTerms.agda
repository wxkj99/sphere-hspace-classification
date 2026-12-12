{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelRemainingTerms where

-- The original next-page inverse chooses a specific current basis.
-- Quoting that basis gives a retained word, and the existing unit/flag
-- rewriting identifies it with the quote of the original next basis.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelRepresentatives as Representatives
import Hopf.StableRecognitionBorelRemainingBasis as Remaining
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelNamedTermsSupport as Support

module At (m : ℕ) (positive : 0 < m) (Q k p q : ℕ) where
  private
    module A = Pool.At m positive Q
    module R = Representatives.Step A.B.pool k p q
    module B = Remaining.At A.B.pool k p q
    module T = Named.At m positive Q
    module S = Support.At m positive Q

  expression : R.A.Next.C.Basis → T.T.Term
  expression b = T.actual k (fst (B.basis b))

  next-expression : R.A.Next.C.Basis → T.T.Term
  next-expression b = T.actual (suc k) (fst b)

  supported : (b : R.A.Next.C.Basis) → S.Active (suc k) (expression b)
  supported b = S.actual-retained k (B.output b)

  same : (b : R.A.Next.C.Basis) → T.T.Same (expression b) (next-expression b)
  same b = subst (λ raw → T.T.Same (expression b) (T.actual (suc k) raw))
    (B.next-value b) (T.actual-next-expression k (B.output b))
