{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiniteDecoderStep where

-- Pure finite recursion for any specified pointed loop decoder.
-- Appending one innermost decoding step agrees with the next finite
-- decoder.  The actual height transport and loop reassociation remain
-- in the final square; no sign or coherence is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionLongRelativeLES as Identity

height-suc : (a q : ℕ) → Height.height a (suc q) ≡ suc (Height.height a q)
height-suc zero q = refl
height-suc (suc a) q = height-suc a (suc q)

module At (A : ℕ → Pointed₀) (step : (q : ℕ) → Ω (A (suc q)) →∙ A q) where

  Loops : (a q : ℕ) → Pointed₀
  Loops a q = (Ω^ a) (A (Height.height a q))

  decode : (a q : ℕ) → Loops a q →∙ A q
  decode zero q = id∙ (A q)
  decode (suc a) q = step q ∘∙ Ω→ (decode a (suc q))

  last-step : (a q : ℕ) → Loops (suc a) q →∙ Loops a q
  last-step zero q = step q
  last-step (suc a) q = Ω→ (last-step a (suc q))

  append : (a q : ℕ) → decode a q ∘∙ last-step a q ≡ decode (suc a) q
  append zero q = ∘∙-idʳ (step q)
    ∙ sym (cong (step q ∘∙_) (Identity.loop-identity (A (suc q)))
      ∙ ∘∙-idˡ (step q))
  append (suc a) q =
    ∘∙-assoc (step q) (Ω→ (decode a (suc q))) (Ω→ (last-step a (suc q)))
    ∙ cong (step q ∘∙_)
      (sym (Ω→∘∙ (decode a (suc q)) (last-step a (suc q)))
        ∙ cong Ω→ (append a (suc q)))

  -- Before the degree path is transported, the recursive last-step is
  -- literally Omega of its predecessor.  This makes the whole pointed
  -- PathP, including its point paths, an elementary recursion.
  last-coordinate : (a q : ℕ)
    → PathP (λ i → (Ω^ a) (Ω (A (height-suc a q i))) →∙ Loops a q)
        (last-step a q ∘∙ Reassociate.map a (A (Height.height a (suc q))))
        (Ω^→ a (step (Height.height a q)))
  last-coordinate zero q = ∘∙-idˡ (step q)
  last-coordinate (suc a) q = subst
    (λ initial → PathP
      (λ i → (Ω^ (suc a)) (Ω (A (height-suc (suc a) q i))) →∙ Loops (suc a) q)
      initial (Ω^→ (suc a) (step (Height.height (suc a) q))))
    (Ω→∘∙ (last-step a (suc q))
      (Reassociate.map a (A (Height.height a (suc (suc q))))))
    (λ i → Ω→ (last-coordinate a (suc q) i))

  append-coordinate : (a q : ℕ)
    → PathP (λ i → (Ω^ a) (Ω (A (height-suc a q i))) →∙ A q)
        (decode (suc a) q ∘∙ Reassociate.map a (A (Height.height a (suc q))))
        (decode a q ∘∙ Ω^→ a (step (Height.height a q)))
  append-coordinate a q = subst
    (λ initial → PathP
      (λ i → (Ω^ a) (Ω (A (height-suc a q i))) →∙ A q)
      initial (decode a q ∘∙ Ω^→ a (step (Height.height a q))))
    (sym (cong (_∘∙ Reassociate.map a (A (Height.height a (suc q))))
        (sym (append a q))
      ∙ ∘∙-assoc (decode a q) (last-step a q)
        (Reassociate.map a (A (Height.height a (suc q))))))
    (λ i → decode a q ∘∙ last-coordinate a q i)

  raised-decoder : (a q : ℕ) → (Ω^ (suc a)) (A (suc (Height.height a q))) →∙ A q
  raised-decoder a q = subst (λ d → (Ω^ (suc a)) (A d) →∙ A q)
    (height-suc a q) (decode (suc a) q)

  square : (a q : ℕ)
    → raised-decoder a q ∘∙ Reassociate.map a (A (suc (Height.height a q)))
      ≡ decode a q ∘∙ Ω^→ a (step (Height.height a q))
  square a q = sym (fromPathP transported) ∙ fromPathP (append-coordinate a q)
    where
    decoder-path : PathP
      (λ i → (Ω^ (suc a)) (A (height-suc a q i)) →∙ A q)
      (decode (suc a) q) (raised-decoder a q)
    decoder-path = subst-filler (λ d → (Ω^ (suc a)) (A d) →∙ A q)
      (height-suc a q) (decode (suc a) q)

    transported : PathP (λ i → (Ω^ a) (Ω (A (height-suc a q i))) →∙ A q)
      (decode (suc a) q ∘∙ Reassociate.map a (A (Height.height a (suc q))))
      (raised-decoder a q ∘∙ Reassociate.map a (A (suc (Height.height a q))))
    transported i = decoder-path i ∘∙ Reassociate.map a (A (height-suc a q i))
