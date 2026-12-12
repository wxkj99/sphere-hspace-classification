{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBoundaryMapComparison where

-- Resolve the first-quadrant decisions generically, before specializing
-- to the concrete integral modules. Nonexistent neighbors are the
-- actual zero modules and have a unique map value.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (isPropUnit*)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionBorelGridDecisions as Decision

module Over {ℓ : Level} (R : Ring ℓ) where
  private
    module G = Grid.FiniteGrid {ℓ = ℓ} R
    module D = Decision.Over {ℓ = ℓ} R

  incoming : (s : ℕ) (E F : G.Grid) (p q : ℕ) (A B : LeftModule R ℓ)
    (f : (a : ℕ) → a + suc (suc s) ≡ p → LeftModuleHom (E a (q + suc s)) A)
    (g : (a : ℕ) → a + suc (suc s) ≡ p → LeftModuleHom B (F a (q + suc s)))
    (f0 : LeftModuleHom G.Zero A) (g0 : LeftModuleHom B G.Zero)
    (middle : LeftModuleHom A B) (map : G.GridMap E F)
    → (∀ a position x → fst (g a position) (fst middle (fst (f a position) x))
      ≡ fst (map a (q + suc s)) x)
    → ∀ x → fst (D.incoming-from s F p q B g g0)
        (fst middle (fst (D.incoming-to s E p q A f f0) x))
      ≡ fst (G.incoming-map s map p q) x
  incoming s E F p q A B f g f0 g0 middle map positive x with ≤Dec (suc (suc s)) p
  ... | yes (a , position) = positive a position x
  ... | no _ = isPropUnit* _ _

  outgoing : (s : ℕ) (E F : G.Grid) (p q : ℕ) (A B : LeftModule R ℓ)
    (f : (b : ℕ) → b + suc s ≡ q → LeftModuleHom (E (p + suc (suc s)) b) A)
    (g : (b : ℕ) → b + suc s ≡ q → LeftModuleHom B (F (p + suc (suc s)) b))
    (f0 : LeftModuleHom G.Zero A) (g0 : LeftModuleHom B G.Zero)
    (middle : LeftModuleHom A B) (map : G.GridMap E F)
    → (∀ b position x → fst (g b position) (fst middle (fst (f b position) x))
      ≡ fst (map (p + suc (suc s)) b) x)
    → ∀ x → fst (D.outgoing-from s F p q B g g0)
        (fst middle (fst (D.outgoing-to s E p q A f f0) x))
      ≡ fst (G.outgoing-map s map p q) x
  outgoing s E F p q A B f g f0 g0 middle map positive x with ≤Dec (suc s) q
  ... | yes (b , position) = positive b position x
  ... | no _ = isPropUnit* _ _
