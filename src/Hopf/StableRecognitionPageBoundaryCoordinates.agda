{-# OPTIONS --safe #-}
module Hopf.StableRecognitionPageBoundaryCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.LinearMapOperations using (zeroHom)
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionBorelGridDecisions as Decisions

module Over {ℓ : Level} (R : Ring ℓ) where
  module G = Grid.FiniteGrid {ℓ = ℓ} R
  module D = Decisions.Over {ℓ = ℓ} R

  incoming : (s : ℕ) (E : G.Grid) (p q : ℕ) (N : LeftModule R ℓ)
    → ((a : ℕ) → a + suc (suc s) ≡ p → LinearIso (E a (q + suc s)) N)
    → (¬ (suc (suc s) ≤ p) → isContr (fst N))
    → LinearIso (G.incoming s E p q) N
  incoming s E p q N positive vanishes = record
    { forward = D.incoming-to s E p q N f zeroHom
    ; backward = D.incoming-from s E p q N g zeroHom
    ; section = D.incoming-section s E p q N f g zeroHom zeroHom
        (λ a pos → LinearIso.section (positive a pos))
        (λ bad x → isContr→isProp (vanishes bad) _ x)
    ; retract = D.incoming-retraction s E p q N f g zeroHom zeroHom
        (λ a pos → LinearIso.retract (positive a pos)) (λ bad x → refl)
    }
    where
    f = λ a pos → LinearIso.forward (positive a pos)
    g = λ a pos → LinearIso.backward (positive a pos)

  outgoing : (s : ℕ) (E : G.Grid) (p q : ℕ) (N : LeftModule R ℓ)
    → ((b : ℕ) → b + suc s ≡ q → LinearIso (E (p + suc (suc s)) b) N)
    → (¬ (suc s ≤ q) → isContr (fst N))
    → LinearIso (G.outgoing s E p q) N
  outgoing s E p q N positive vanishes = record
    { forward = D.outgoing-to s E p q N f zeroHom
    ; backward = D.outgoing-from s E p q N g zeroHom
    ; section = D.outgoing-section s E p q N f g zeroHom zeroHom
        (λ b pos → LinearIso.section (positive b pos))
        (λ bad x → isContr→isProp (vanishes bad) _ x)
    ; retract = D.outgoing-retraction s E p q N f g zeroHom zeroHom
        (λ b pos → LinearIso.retract (positive b pos)) (λ bad x → refl)
    }
    where
    f = λ b pos → LinearIso.forward (positive b pos)
    g = λ b pos → LinearIso.backward (positive b pos)
