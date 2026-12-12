{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelGridDecisions where

-- Resolve first-quadrant decisions before specializing the coefficient
-- ring.  This keeps concrete integral module structures out of Agda's
-- dependent with-abstraction while preserving the exact grid modules.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
import Hopf.StableRecognitionFiniteComparisonGrid as Comparison

module Over {ℓ : Level} (R : Ring ℓ) where
  module G = Comparison.FiniteGrid R

  incoming-to : (k : ℕ) (E : G.Grid) (p q : ℕ) (M : LeftModule R ℓ)
    → ((a : ℕ) → a + suc (suc k) ≡ p → LeftModuleHom (E a (q + suc k)) M)
    → LeftModuleHom G.Zero M
    → LeftModuleHom (G.incoming k E p q) M
  incoming-to k E p q M positive negative with ≤Dec (suc (suc k)) p
  ... | yes (a , position) = positive a position
  ... | no _ = negative

  incoming-from : (k : ℕ) (E : G.Grid) (p q : ℕ) (M : LeftModule R ℓ)
    → ((a : ℕ) → a + suc (suc k) ≡ p → LeftModuleHom M (E a (q + suc k)))
    → LeftModuleHom M G.Zero
    → LeftModuleHom M (G.incoming k E p q)
  incoming-from k E p q M positive negative with ≤Dec (suc (suc k)) p
  ... | yes (a , position) = positive a position
  ... | no _ = negative

  outgoing-to : (k : ℕ) (E : G.Grid) (p q : ℕ) (M : LeftModule R ℓ)
    → ((b : ℕ) → b + suc k ≡ q → LeftModuleHom (E (p + suc (suc k)) b) M)
    → LeftModuleHom G.Zero M
    → LeftModuleHom (G.outgoing k E p q) M
  outgoing-to k E p q M positive negative with ≤Dec (suc k) q
  ... | yes (b , position) = positive b position
  ... | no _ = negative

  outgoing-from : (k : ℕ) (E : G.Grid) (p q : ℕ) (M : LeftModule R ℓ)
    → ((b : ℕ) → b + suc k ≡ q → LeftModuleHom M (E (p + suc (suc k)) b))
    → LeftModuleHom M G.Zero
    → LeftModuleHom M (G.outgoing k E p q)
  outgoing-from k E p q M positive negative with ≤Dec (suc k) q
  ... | yes (b , position) = positive b position
  ... | no _ = negative

  incoming-section : (k : ℕ) (E : G.Grid) (p q : ℕ) (M : LeftModule R ℓ)
    (f : (a : ℕ) → a + suc (suc k) ≡ p → LeftModuleHom (E a (q + suc k)) M)
    (g : (a : ℕ) → a + suc (suc k) ≡ p → LeftModuleHom M (E a (q + suc k)))
    (f0 : LeftModuleHom G.Zero M) (g0 : LeftModuleHom M G.Zero)
    → (∀ a position x → fst (f a position) (fst (g a position) x) ≡ x)
    → (∀ (bad : ¬ (suc (suc k) ≤ p)) x → fst f0 (fst g0 x) ≡ x)
    → ∀ x → fst (incoming-to k E p q M f f0) (fst (incoming-from k E p q M g g0) x) ≡ x
  incoming-section k E p q M f g f0 g0 positive negative x with ≤Dec (suc (suc k)) p
  ... | yes (a , position) = positive a position x
  ... | no bad = negative bad x

  incoming-retraction : (k : ℕ) (E : G.Grid) (p q : ℕ) (M : LeftModule R ℓ)
    (f : (a : ℕ) → a + suc (suc k) ≡ p → LeftModuleHom (E a (q + suc k)) M)
    (g : (a : ℕ) → a + suc (suc k) ≡ p → LeftModuleHom M (E a (q + suc k)))
    (f0 : LeftModuleHom G.Zero M) (g0 : LeftModuleHom M G.Zero)
    → (∀ a position x → fst (g a position) (fst (f a position) x) ≡ x)
    → (∀ (bad : ¬ (suc (suc k) ≤ p)) x → fst g0 (fst f0 x) ≡ x)
    → ∀ x → fst (incoming-from k E p q M g g0) (fst (incoming-to k E p q M f f0) x) ≡ x
  incoming-retraction k E p q M f g f0 g0 positive negative x with ≤Dec (suc (suc k)) p
  ... | yes (a , position) = positive a position x
  ... | no bad = negative bad x

  outgoing-section : (k : ℕ) (E : G.Grid) (p q : ℕ) (M : LeftModule R ℓ)
    (f : (b : ℕ) → b + suc k ≡ q → LeftModuleHom (E (p + suc (suc k)) b) M)
    (g : (b : ℕ) → b + suc k ≡ q → LeftModuleHom M (E (p + suc (suc k)) b))
    (f0 : LeftModuleHom G.Zero M) (g0 : LeftModuleHom M G.Zero)
    → (∀ b position x → fst (f b position) (fst (g b position) x) ≡ x)
    → (∀ (bad : ¬ (suc k ≤ q)) x → fst f0 (fst g0 x) ≡ x)
    → ∀ x → fst (outgoing-to k E p q M f f0) (fst (outgoing-from k E p q M g g0) x) ≡ x
  outgoing-section k E p q M f g f0 g0 positive negative x with ≤Dec (suc k) q
  ... | yes (b , position) = positive b position x
  ... | no bad = negative bad x

  outgoing-retraction : (k : ℕ) (E : G.Grid) (p q : ℕ) (M : LeftModule R ℓ)
    (f : (b : ℕ) → b + suc k ≡ q → LeftModuleHom (E (p + suc (suc k)) b) M)
    (g : (b : ℕ) → b + suc k ≡ q → LeftModuleHom M (E (p + suc (suc k)) b))
    (f0 : LeftModuleHom G.Zero M) (g0 : LeftModuleHom M G.Zero)
    → (∀ b position x → fst (g b position) (fst (f b position) x) ≡ x)
    → (∀ (bad : ¬ (suc k ≤ q)) x → fst g0 (fst f0 x) ≡ x)
    → ∀ x → fst (outgoing-from k E p q M g g0) (fst (outgoing-to k E p q M f f0) x) ≡ x
  outgoing-retraction k E p q M f g f0 g0 positive negative x with ≤Dec (suc k) q
  ... | yes (b , position) = positive b position x
  ... | no bad = negative bad x
