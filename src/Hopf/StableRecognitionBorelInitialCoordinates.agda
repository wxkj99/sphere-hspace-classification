{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialCoordinates where

-- The model side of the bounded reverse-comparison initial coordinates.
-- The rank is the explicit finite rank of the ORIGINAL fibre monomials;
-- this construction does not require the fibre recognition theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using (Fin)
import Cubical.Data.SumFin as SF
open import Hopf.StableRecognitionIndices using (Mon)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear
import Hopf.StableRecognitionBorelActualPool as Actual
import Hopf.StableRecognitionBorelInitialBasis as Initial
import Hopf.StableRecognitionBorelFiniteProduct as Product
import Hopf.StableRecognitionBorelBasisEquivalence as Reindex
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionBorelCountdown as Pages
import Hopf.StableRecognitionFiniteMonomials as Fiber

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  module A = Actual.At m positive Q
  module I = Initial.At m positive Q
  module F = Fiber.Finite m positive Q

  opaque
    rank : (q : ℕ) → q ≤ Q → ℕ
    rank q bound = fst (F.finite-monomials q bound)

    enumeration : (q : ℕ) (bound : q ≤ Q) → Mon m q ≃ SF.Fin (rank q bound)
    enumeration q bound = snd (F.finite-monomials q bound)

  module WithEnumeration (p q : ℕ) (bound : q ≤ Q)
    (N : ℕ) (e : Mon m q ≃ SF.Fin N) where
    module R = Reindex.On (I.initial-basis-iso p q bound)
    module C = Product.On (A.BottomBasis p) (Mon m q) N e

    SourceBasis = Graded.At.C.Basis 1 (Pages.labels 1 A.B.pool) p q

    coordinate-iso : Iso (F₂ SourceBasis) (Fin N → F₂ (A.BottomBasis p))
    coordinate-iso = compIso R.free-iso C.nat-coordinate-iso

    coordinates : F₂ SourceBasis ≃ (Fin N → F₂ (A.BottomBasis p))
    coordinates = isoToEquiv coordinate-iso

    coordinate : Fin N → Linear SourceBasis (A.BottomBasis p)
    coordinate i = C.nat-coordinate i ∘L R.forward

    coordinate-formula : ∀ v i → fst coordinates v i ≡ run (coordinate i) v
    coordinate-formula v i = refl

    coordinate-add : ∀ u v → fst coordinates (u ⊕ v)
      ≡ (λ i → fst coordinates u i ⊕ fst coordinates v i)
    coordinate-add u v = funExt λ i → add-law (coordinate i) u v

  module Degree (p q : ℕ) (bound : q ≤ Q) = WithEnumeration p q bound (rank q bound) (enumeration q bound)
