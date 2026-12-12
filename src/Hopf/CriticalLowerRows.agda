module Hopf.CriticalLowerRows where

open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
import Hopf.Algebra as Algebra
import Hopf.SquareOneExactness as SqOne
import Hopf.SquareTwo as SqTwo
import Hopf.RelationRows as R

-- The first two rows are proved at every total degree. Any remaining
-- row below k forces k≥3, exactly where Algebra.right-exact applies.
prefix : (k : ℕ) → R.Colon k
prefix k zero below = SqOne.right-exact k
prefix k (suc zero) below = SqTwo.right-exact k
prefix k (suc (suc j)) below = Algebra.right-exact k
  (≤-trans (suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))) below)
  (suc (suc j)) below
