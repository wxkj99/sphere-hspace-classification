{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiberPathConnect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionSmashNullSquareSplit as Path

-- Naturality for the exact inverse pointed equivalence used by the
-- project's long-fiber coordinates.  Its JRefl point correction is
-- explicitly normalized at the induction base.
backward : {A B : Pointed₀} (f g : A →∙ B) (p : f ≡ g)
  → Path.inverse-map (cong fiber∙ p) ∘∙ Boundary.basic g ≡ Boundary.basic f
backward {A} {B} f g p = J
  (λ g p → Path.inverse-map (cong fiber∙ p) ∘∙ Boundary.basic g ≡ Boundary.basic f)
  (cong (_∘∙ Boundary.basic f) (Path.inverse-refl (fiber∙ f))
   ∙ ∘∙-idʳ (Boundary.basic f)) p
