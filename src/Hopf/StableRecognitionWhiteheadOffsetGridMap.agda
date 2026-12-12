{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetGridMap where

-- One actual map family for all physical cells and pages. The arbitrary
-- extension outside exact-coordinate range is never used by a valid
-- native window; every valid value is the specified offset equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Module
open import Bott.Algebra.LinearMapOperations using (zeroHom)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionOffsetCoordinateDecision as Coordinate
import Hopf.StableRecognitionDecidableLinearMaps as Decision
import Hopf.StableRecognitionWhiteheadOffsetPhysicalPages as Physical

module At (B : Type) (F : B → Type) (amount M : ℕ) where
  private
    module P = Physical.Sections B F

  map : (s p q : ℕ) → LeftModuleHom (P.page M s p q) (P.page (height amount M) s p q)
  map s p q = Decision.choose (Coordinate.decide M s p q)
    (λ c → fst (fst (P.height-equivalence amount c)) , snd (P.height-equivalence amount c)) zeroHom

  value : ∀ {s p q} (c : Coordinates M s p q) (x : fst (P.page M s p q))
    → fst (map s p q) x ≡ fst (fst (P.height-equivalence amount c)) x
  value {s} {p} {q} c x = Decision.on-witness Coordinate.is-prop (Coordinate.decide M s p q)
    (λ c → fst (fst (P.height-equivalence amount c)) , snd (P.height-equivalence amount c)) zeroHom c x

  equivalence : ∀ {s p q} (c : Coordinates M s p q) → isEquiv (fst (map s p q))
  equivalence c = subst isEquiv (sym (funExt (value c))) (snd (fst (P.height-equivalence amount c)))

  comparison : (s : ℕ) → Grid.G.Comparison
  comparison s .Grid.G.Comparison.source = P.page M s
  comparison s .Grid.G.Comparison.target = P.page (height amount M) s
  comparison s .Grid.G.Comparison.map = map s
