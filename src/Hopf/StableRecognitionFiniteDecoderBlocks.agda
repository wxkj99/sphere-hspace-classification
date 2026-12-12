{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiniteDecoderBlocks where

-- Two actual finite decoder blocks are one decoder after the specified
-- loop concatenation and the displayed degree cast.  The proof recurses
-- on the OUTER block, and hence does not permute the loop coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionFiniteDecoderStep as Finite
import Hopf.StableRecognitionFiniteLoopConcatenation as Loops
import Hopf.StableRecognitionLongRelativeLES as Identity

collect-natural : {X Y : Pointed₀} (k l : ℕ) (f : X →∙ Y)
  → Loops.collect k l Y ∘∙ Ω^→ l (Ω^→ k f)
    ≡ Ω^→ (l + k) f ∘∙ Loops.collect k l X
collect-natural k zero f = ∘∙-idʳ (Ω^→ k f) ∙ sym (∘∙-idˡ (Ω^→ k f))
collect-natural {X} {Y} k (suc l) f =
  sym (Ω→∘∙ (Loops.collect k l Y) (Ω^→ l (Ω^→ k f)))
  ∙ cong Ω→ (collect-natural k l f)
  ∙ Ω→∘∙ (Ω^→ (l + k) f) (Loops.collect k l X)

module At (A : ℕ → Pointed₀) (step : (q : ℕ) → Ω (A (suc q)) →∙ A q) where
  private
    module D = Finite.At A step

  block : (k l q : ℕ)
    → (Ω^ l) ((Ω^ k) (A (Height.height k (Height.height l q)))) →∙ A q
  block k l q = D.decode l q ∘∙ Ω^→ l (D.decode k (Height.height l q))

  block-path : (k l q : ℕ)
    → PathP (λ i → (Ω^ l) ((Ω^ k) (A (Loops.degree k l q i))) →∙ A q)
        (block k l q)
        (D.decode (l + k) q ∘∙ Loops.collect k l (A (Height.height (l + k) q)))
  block-path k zero q = ∘∙-idʳ (D.decode k q) ∙ sym (∘∙-idˡ (D.decode k q))
  block-path k (suc l) q = subst2
    (λ initial final → PathP
      (λ i → (Ω^ (suc l)) ((Ω^ k) (A (Loops.degree k (suc l) q i))) →∙ A q)
      initial final)
    (sym start) finish (λ i → step q ∘∙ Ω→ (block-path k l (suc q) i))
    where
    start : block k (suc l) q ≡ step q ∘∙ Ω→ (block k l (suc q))
    start = ∘∙-assoc (step q) (Ω→ (D.decode l (suc q)))
        (Ω→ (Ω^→ l (D.decode k (Height.height l (suc q)))))
      ∙ cong (step q ∘∙_) (sym (Ω→∘∙ (D.decode l (suc q))
          (Ω^→ l (D.decode k (Height.height l (suc q))))))

    finish : step q ∘∙ Ω→ (D.decode (l + k) (suc q)
        ∘∙ Loops.collect k l (A (Height.height (l + k) (suc q))))
      ≡ D.decode (suc l + k) q
        ∘∙ Loops.collect k (suc l) (A (Height.height (suc l + k) q))
    finish = cong (step q ∘∙_)
        (Ω→∘∙ (D.decode (l + k) (suc q))
          (Loops.collect k l (A (Height.height (l + k) (suc q)))))
      ∙ sym (∘∙-assoc (step q) (Ω→ (D.decode (l + k) (suc q)))
          (Ω→ (Loops.collect k l (A (Height.height (l + k) (suc q))))))

  cast : {d e : ℕ} → d ≡ e → A d →∙ A e
  cast = subst∙ A

  private
    cast-refl : (d : ℕ) → cast (refl {x = d}) ≡ id∙ (A d)
    cast-refl d = subst∙refl A

    nested-cast-refl : (k l d : ℕ)
      → Ω^→ l (Ω^→ k (cast (refl {x = d}))) ≡ id∙ ((Ω^ l) ((Ω^ k) (A d)))
    nested-cast-refl k l d = cong (λ f → Ω^→ l (Ω^→ k f)) (cast-refl d)
      ∙ cong (Ω^→ l) (Identity.loops-identity k (A d))
      ∙ Identity.loops-identity l ((Ω^ k) (A d))

  along-domain : (k l q : ℕ) {d e : ℕ} (p : d ≡ e)
    (f : (Ω^ l) ((Ω^ k) (A d)) →∙ A q)
    (g : (Ω^ l) ((Ω^ k) (A e)) →∙ A q)
    → PathP (λ i → (Ω^ l) ((Ω^ k) (A (p i))) →∙ A q) f g
    → f ≡ g ∘∙ Ω^→ l (Ω^→ k (cast p))
  along-domain k l q {d} = J
    (λ e p → (f : (Ω^ l) ((Ω^ k) (A d)) →∙ A q)
      (g : (Ω^ l) ((Ω^ k) (A e)) →∙ A q)
      → PathP (λ i → (Ω^ l) ((Ω^ k) (A (p i))) →∙ A q) f g
      → f ≡ g ∘∙ Ω^→ l (Ω^→ k (cast p)))
    (λ f g h → h ∙ sym
      (cong (g ∘∙_) (nested-cast-refl k l d) ∙ ∘∙-idˡ g))

  -- Every operation in this equation is specified: the actual two
  -- decoders, the literal degree cast, and the unswapped loop collector.
  coordinates : (k l q : ℕ)
    → block k l q ≡
      (D.decode (l + k) q ∘∙ Ω^→ (l + k) (cast (Loops.degree k l q)))
        ∘∙ Loops.collect k l (A (Height.height k (Height.height l q)))
  coordinates k l q = along-domain k l q (Loops.degree k l q) (block k l q)
      (D.decode (l + k) q ∘∙ Loops.collect k l (A (Height.height (l + k) q)))
      (block-path k l q)
    ∙ ∘∙-assoc (D.decode (l + k) q)
        (Loops.collect k l (A (Height.height (l + k) q)))
        (Ω^→ l (Ω^→ k (cast (Loops.degree k l q))))
    ∙ cong (D.decode (l + k) q ∘∙_)
        (collect-natural k l (cast (Loops.degree k l q)))
    ∙ sym (∘∙-assoc (D.decode (l + k) q)
        (Ω^→ (l + k) (cast (Loops.degree k l q)))
        (Loops.collect k l (A (Height.height k (Height.height l q)))))
