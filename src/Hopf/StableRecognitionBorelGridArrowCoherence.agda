{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelGridArrowCoherence where

-- The model's actual decision-selected up/down arrows, not just their
-- unreindexed representatives, are the same global differential.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Module
open import Bott.Algebra.LinearMapOperations using (zeroHom)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelGrading using (Labels)
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionBorelGrid as Borel
import Hopf.StableRecognitionBorelGradedHomology as Homology
import Hopf.StableRecognitionBorelBasisEquivalence as Reindex
import Hopf.StableRecognitionGridPositiveCoordinates as Positive

module At (s : ℕ) (ls : Labels) (a b : ℕ) where
  private
    module G = Grid.FiniteGrid Integral.ℤRing
    module P = Positive.Over Integral.ℤRing
    module E = Borel.At s ls
    module T = E.Coordinate (a + suc (suc s)) b
    module S = E.Coordinate a (b + suc s)

  input-coordinate = P.incoming s E.page (a + suc (suc s)) b (a , refl)
  output-coordinate = P.outgoing s E.page a (b + suc s) (b , refl)

  private
    in-value : ∀ x → run (Reindex.On.forward (T.in-basis-iso a refl))
        (fst (LinearIso.forward input-coordinate) x) ≡ fst T.in-forward x
    in-value = P.incoming-to-positive s E.page (a + suc (suc s)) b
      (Homology.freeModule T.W.L.Basis)
      (λ c position → Homology.module-map (Reindex.On.forward (T.in-basis-iso c position)))
      zeroHom (a , refl)

    out-value : ∀ x → fst (LinearIso.forward output-coordinate) (fst S.out-backward x)
      ≡ run (Reindex.On.backward (S.out-basis-iso b refl)) x
    out-value = P.outgoing-from-positive s E.page a (b + suc s)
      (Homology.freeModule S.W.R.Basis)
      (λ c position → Homology.module-map (Reindex.On.backward (S.out-basis-iso c position)))
      zeroHom (b , refl)

    remaining-coordinate : ∀ x → run (Reindex.On.forward (T.incoming-target-iso a refl)) x
      ≡ run (Reindex.On.backward (S.out-basis-iso b refl)) x
    remaining-coordinate = linear-ext
      (Reindex.On.forward (T.incoming-target-iso a refl))
      (Reindex.On.backward (S.out-basis-iso b refl))
      (λ x → Reindex.On.forward-basis (T.incoming-target-iso a refl) x
        ∙ cong single (Σ≡Prop (λ _ → isProp× (isSetℕ _ _) (isSetℕ _ _)) refl)
        ∙ sym (Reindex.On.backward-basis (S.out-basis-iso b refl) x))

  same-arrow : (x : fst (G.incoming s E.page (a + suc (suc s)) b))
    → fst (G.Differential.up T.differential) x
      ≡ fst (LinearIso.forward output-coordinate)
        (fst (G.Differential.down S.differential) (fst (LinearIso.forward input-coordinate) x))
  same-arrow x = sym (cong (run T.W.d-in) (in-value x))
    ∙ T.incoming-is-source-outgoing a refl (fst (LinearIso.forward input-coordinate) x)
    ∙ remaining-coordinate (run S.W.d-out (fst (LinearIso.forward input-coordinate) x))
    ∙ sym (out-value (run S.W.d-out (fst (LinearIso.forward input-coordinate) x)))
