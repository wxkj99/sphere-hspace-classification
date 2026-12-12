{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedGridArrowCoherence where

-- Normalize both first-quadrant decisions in the actual geometric
-- up/down arrows.  The remaining equality is the already proved
-- equality of the same indexed exact-couple differential.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Bott.Algebra.LinearMapOperations using (zeroHom)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionGridPositiveCoordinates as Positive
import Hopf.StableRecognitionDerivedGridCoherence as Common

module At (B : Type) (F : B → Type) (D s a b : ℕ)
  (pages : suc s ≤ guard D)
  (target-total : (a + suc (suc s)) + b ≤ guard D)
  (source-total : a + (b + suc s) ≤ guard D) where
  private
    module G = Grid.FiniteGrid Integral.ℤRing
    module P = Positive.Over Integral.ℤRing
    module E = Finite.At B F D
    module T = E.Step s (a + suc (suc s)) b pages target-total
    module S = E.Step s a (b + suc s) pages source-total
    module C = Common.At B F D s a b pages target-total source-total

  input-coordinate = P.incoming s (E.page s) (a + suc (suc s)) b (a , refl)
  output-coordinate = P.outgoing s (E.page s) a (b + suc s) (b , refl)

  private
    in-value : ∀ x
      → fst (LinearIso.forward (E.coordinate (Coordinates.incoming T.next-position a refl)))
          (fst (LinearIso.forward input-coordinate) x)
        ≡ fst (LinearIso.forward T.upper-coordinate) x
    in-value = P.incoming-to-positive s (E.page s) (a + suc (suc s)) b (Window.upper T.native)
      (λ c position → LinearIso.forward (E.coordinate (Coordinates.incoming T.next-position c position)))
      zeroHom (a , refl)

    out-value : ∀ x → fst (LinearIso.forward output-coordinate)
        (fst (LinearIso.backward S.lower-coordinate) x)
      ≡ fst (LinearIso.backward (E.coordinate (Coordinates.outgoing S.next-position b refl))) x
    out-value = P.outgoing-from-positive s (E.page s) a (b + suc s) (Window.lower S.native)
      (λ c position → LinearIso.backward (E.coordinate (Coordinates.outgoing S.next-position c position)))
      zeroHom (b , refl)

  same-arrow : (x : fst (G.incoming s (E.page s) (a + suc (suc s)) b))
    → fst (G.Differential.up T.differential) x
      ≡ fst (LinearIso.forward output-coordinate)
        (fst (G.Differential.down S.differential) (fst (LinearIso.forward input-coordinate) x))
  same-arrow x = sym (cong (λ z → fst (LinearIso.backward T.center-coordinate)
      (fst (Window.up T.native) z)) (in-value x))
    ∙ C.incoming-is-source-outgoing (fst (LinearIso.forward input-coordinate) x)
    ∙ sym (out-value (fst (Window.down S.native)
      (fst (LinearIso.forward S.center-coordinate) (fst (LinearIso.forward input-coordinate) x))))
