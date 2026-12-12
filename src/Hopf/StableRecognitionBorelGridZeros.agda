{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelGridZeros where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (isContrUnit*)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Ring using (Ring)
import Hopf.StableRecognitionFiniteComparisonGrid as Grid

-- First-quadrant decisions are resolved generically before concrete
-- geometric modules are substituted, avoiding dependent large-record
-- expansion without changing any boundary module.
module Over {ℓ : Level} (R : Ring ℓ) where
  module G = Grid.FiniteGrid {ℓ = ℓ} R

  incoming : (s : ℕ) (E : G.Grid) (p q : ℕ)
    → ((a : ℕ) → a + suc (suc s) ≡ p → isContr (fst (E a (q + suc s))))
    → isContr (fst (G.incoming s E p q))
  incoming s E p q small with ≤Dec (suc (suc s)) p
  ... | yes (a , position) = small a position
  ... | no _ = isContrUnit*

  outgoing : (s : ℕ) (E : G.Grid) (p q : ℕ)
    → ((b : ℕ) → b + suc s ≡ q → isContr (fst (E (p + suc (suc s)) b)))
    → isContr (fst (G.outgoing s E p q))
  outgoing s E p q small with ≤Dec (suc s) q
  ... | yes (b , position) = small b position
  ... | no _ = isContrUnit*

  incoming-outside : (s : ℕ) (E : G.Grid) (p q : ℕ) → p < suc (suc s)
    → isContr (fst (G.incoming s E p q))
  incoming-outside s E p q below = incoming s E p q
    (λ a position → Empty.rec (<-asym below (a , position)))

  outgoing-outside : (s : ℕ) (E : G.Grid) (p q : ℕ) → q < suc s
    → isContr (fst (G.outgoing s E p q))
  outgoing-outside s E p q below = outgoing s E p q
    (λ b position → Empty.rec (<-asym below (b , position)))
