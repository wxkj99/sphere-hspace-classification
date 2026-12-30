{-# OPTIONS --safe #-}
module Hopf.Triple.Tables where

-- One cycle works for every q = 2^(k+1). The labels plain i and up i
-- stand for i q and i q + 1. A cell (b,c) in row a means Sqᵃ | Sqᵇ | Sqᶜ.
-- The identity in (5q,0,3q+1) closes both row 5q and column 3q+1.
-- Only the first cell of row 4q meets the Sq¹ axis.
open import Basics
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool using (DecBool→Dec; True)
open import Cubical.Data.Unit using (tt)
open import Hopf.ModTwo using (All; decAll)
open import Hopf.Triple.Degrees
open import Hopf.Triple.Certificate using (Valid; Line; line?)
open import Hopf.Triple.Transpose using (columns)

tail : List Cell
tail = (up 0 , plain 4) ∷ (plain 1 , up 3) ∷ (up 2 , plain 2) ∷ (up 3 , plain 1) ∷ []

rest : List Row
rest =
  (up 0 , (plain 2 , plain 6) ∷ (plain 4 , plain 4) ∷ (plain 6 , plain 2) ∷ []) ∷
  (plain 1 , (up 1 , plain 6) ∷ (up 3 , plain 4) ∷ (up 4 , plain 3) ∷ (up 5 , plain 2) ∷ []) ∷
  (up 1 , (plain 1 , plain 6) ∷ (plain 3 , plain 4) ∷ (plain 4 , plain 3) ∷ (plain 5 , plain 2) ∷ []) ∷
  (plain 2 , (up 0 , plain 6) ∷ (up 3 , plain 3) ∷ (plain 3 , up 3) ∷
             (up 5 , plain 1) ∷ (plain 5 , up 1) ∷ (plain 6 , up 0) ∷ []) ∷
  (up 4 , (plain 1 , plain 3) ∷ (plain 2 , plain 2) ∷ (plain 3 , plain 1) ∷ []) ∷
  (plain 5 , (up 0 , plain 3) ∷ (plain 0 , up 3) ∷ []) ∷
  (plain 6 , (up 0 , plain 2) ∷ (up 1 , plain 1) ∷ (plain 1 , up 1) ∷ (plain 2 , up 0) ∷ []) ∷
  []

rows : List Row
rows = (plain 4 , (plain 4 , up 0) ∷ tail) ∷ rest

-- A third drop would need parts ≥ 6 and ≥ 3 in a single cell.
-- Their sum is at most eight, so the last clause covers the entire tail.
private
  check : ∀ u → Dec (All (Valid snd u) rows × All (Valid fst u) (columns rows))
  check u = Dec× (decAll (line? snd u) rows) (decAll (line? fst u) (columns rows))

  pass : ∀ u → True (check u)
  pass 0 = tt
  pass 1 = tt
  pass 2 = tt
  pass (suc (suc (suc _))) = tt

  collect : ∀ side rs → (∀ u → All (Valid side u) rs) → All (Line side) rs
  collect side [] h = tt
  collect side (_ ∷ rs) h = (λ u → h u .fst) , collect side rs (λ u → h u .snd)

opaque
  row-test : All (Line snd) rows
  row-test = collect snd rows (λ u → DecBool→Dec (check u) (pass u) .fst)

  column-test : All (Line fst) (columns rows)
  column-test = collect fst (columns rows) (λ u → DecBool→Dec (check u) (pass u) .snd)

  only-one : All (λ p → Large (p .snd)) tail
  only-one = DecBool→Dec (decAll (λ p → ≤Dec 2 (deg 0 (p .snd))) tail) tt

  only-height : All (λ r → Off (r .fst)) rest
  only-height = DecBool→Dec (decAll (λ r → Dec¬ (discreteℕ (deg 0 (r .fst)) 8)) rest) tt
