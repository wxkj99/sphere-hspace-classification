{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingDecoderBlocks where

-- Compose the two ORIGINAL Mapping decoders with arbitrary displayed
-- high-degree paths.  The result is the specified single decoder,
-- after the exact EM pointwise cast and the unswapped loop collector.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→; Ω^→∘∙)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionMappingCoefficientStep as Selected
import Hopf.StableRecognitionFiniteLoopConcatenation as Loops
import Hopf.StableRecognitionFiniteDecoderBlocks as Blocks
import Hopf.StableRecognitionBorelMappingCupSelected as Cast

module At (A : Type) where
  private
    module M = Mapping.At A
    module S = Selected.At A
    module C = Cast.At A
    module B = Blocks.At (Mapping.Mapping A) (λ q → ≃∙map (M.step q))

  decode : (k q : ℕ) → (Ω^ k) (Mapping.Mapping A (Mapping.height k q)) →∙ Mapping.Mapping A q
  decode k q = ≃∙map (M.coordinates∙ k q)

  cast-selected : {d e : ℕ} (p : d ≡ e) → B.cast p ≡ C.cast p
  cast-selected {d} = J (λ e p → B.cast p ≡ C.cast p)
    (subst∙refl (Mapping.Mapping A) ∙ sym (C.cast-refl d))

  opaque
    selected : (k l q : ℕ)
      → decode l q ∘∙ Ω^→ l (decode k (Mapping.height l q))
        ≡ (decode (l + k) q ∘∙ Ω^→ (l + k) (C.cast (Loops.degree k l q)))
          ∘∙ Loops.collect k l (Mapping.Mapping A (Mapping.height k (Mapping.height l q)))
    selected k l q = cong₂ _∘∙_ (sym (S.decoder-selected l q))
        (cong (Ω^→ l) (sym (S.decoder-selected k (Mapping.height l q))))
      ∙ B.coordinates k l q
      ∙ cong (_∘∙ Loops.collect k l (Mapping.Mapping A (Mapping.height k (Mapping.height l q))))
          (cong₂ _∘∙_ (S.decoder-selected (l + k) q)
            (cong (Ω^→ (l + k)) (cast-selected (Loops.degree k l q))))

  module Degrees (k l q H U : ℕ)
    (first : H ≡ Mapping.height k U) (second : U ≡ Mapping.height l q) where
    private
      η = first ∙ cong (Mapping.height k) second
      δ = Loops.degree k l q
      total = l + k
      middle = Mapping.height k (Mapping.height l q)
      Ωfirst = Ω^→ k (C.cast first)
      Ωη = Ω^→ k (C.cast η)
      nested = Ω^→ l Ωη
      totalη = Ω^→ total (C.cast η)
      totalδ = Ω^→ total (C.cast δ)
      collector = Loops.collect k l (Mapping.Mapping A H)
      middle-collector = Loops.collect k l (Mapping.Mapping A middle)

    degree : H ≡ Mapping.height total q
    degree = η ∙ δ

    first-block : (Ω^ k) (Mapping.Mapping A H) →∙ Mapping.Mapping A U
    first-block = decode k U ∘∙ Ωfirst

    block : (Ω^ l) ((Ω^ k) (Mapping.Mapping A H)) →∙ Mapping.Mapping A q
    block = decode l q ∘∙ Ω^→ l (C.cast second ∘∙ first-block)

    private
      first-selected : C.cast second ∘∙ first-block
        ≡ decode k (Mapping.height l q) ∘∙ Ωη
      first-selected = sym (∘∙-assoc (C.cast second) (decode k U) Ωfirst)
        ∙ cong (_∘∙ Ωfirst) (C.coordinates-cast k second)
        ∙ ∘∙-assoc (decode k (Mapping.height l q))
            (Ω^→ k (C.cast (cong (Mapping.height k) second))) Ωfirst
        ∙ cong (decode k (Mapping.height l q) ∘∙_)
            (C.loops-cast-compose k first (cong (Mapping.height k) second))

    opaque
      coordinates : block ≡
        (decode total q ∘∙ Ω^→ total (C.cast degree)) ∘∙ collector
      coordinates = cong (λ f → decode l q ∘∙ Ω^→ l f) first-selected
        ∙ cong (decode l q ∘∙_) (Ω^→∘∙ l (decode k (Mapping.height l q)) Ωη)
        ∙ sym (∘∙-assoc (decode l q) (Ω^→ l (decode k (Mapping.height l q))) nested)
        ∙ cong (_∘∙ nested) (selected k l q)
        ∙ ∘∙-assoc (decode total q ∘∙ totalδ) middle-collector nested
        ∙ cong ((decode total q ∘∙ totalδ) ∘∙_)
            (Blocks.collect-natural k l (C.cast η))
        ∙ sym (∘∙-assoc (decode total q ∘∙ totalδ) totalη collector)
        ∙ cong (_∘∙ collector)
            (∘∙-assoc (decode total q) totalδ totalη
             ∙ cong (decode total q ∘∙_) (C.loops-cast-compose total η δ))
