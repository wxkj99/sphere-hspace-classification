{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedRootPointedMaps where

-- The flattened algebraic maps are homotopy maps of specified actual
-- finite composites of the section-tower pointed transitions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.Module
open import Cubical.Homotopy.Group.Base using (π; πHom)
open import Hopf.StableRecognitionDerivedIndices using (target-stage; source-stage; homotopy-index)
open import Hopf.StableRecognitionIndexedRootTransitions using (target-successor)
import Hopf.StableRecognitionIndexedRootTransitions as Root
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionHomotopyCoordinates as Coordinate
import Hopf.StableRecognitionFiberNaturality as Homotopy
import Hopf.StableRecognitionLongRelativeLES as Identity

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  module T = Tower.Sections B F M
  module P = Pages.Sections B F M
  module R = Root.Roots P.initial

  stage : ℕ → Pointed₀
  stage a = T.Stage a , T.point a

  transition : (a : ℕ) → stage (suc a) →∙ stage a
  transition a = T.transition a , refl

  map : (s a : ℕ) → stage (source-stage s a) →∙ stage (target-stage s a)
  map zero a = idfun∙ (stage a)
  map (suc s) a = transition (target-stage s (s + a)) ∘∙
    (Coordinate.pointed-carry (cong stage (target-successor s (s + a)))
      ∘∙ map s (suc (s + a)))

  transition-value : (s a k : ℕ) (x : fst (R.Source s a k))
    → fst (R.transition s a k) x
      ≡ fst (πHom (suc (homotopy-index s k)) (map s a)) x
  transition-value zero a k x = sym (Identity.π-identity (suc k) (stage a) x)
  transition-value (suc s) a k x =
    cong (fst (πHom (suc (homotopy-index s (suc k))) (transition (target-stage s (s + a)))))
      (cong (R.Coordinates.move (R.target-coordinate s (s + a) (suc k)))
          (transition-value s (suc (s + a)) (suc k) x)
        ∙ sym (Coordinate.π-carry (homotopy-index s (suc k))
            (cong stage (target-successor s (s + a)))
            (fst (πHom (suc (homotopy-index s (suc k))) (map s (suc (s + a)))) x)))
    ∙ sym (Homotopy.π-compose (suc (homotopy-index s (suc k)))
        (transition (target-stage s (s + a)))
        (Coordinate.pointed-carry (cong stage (target-successor s (s + a))))
        (fst (πHom (suc (homotopy-index s (suc k))) (map s (suc (s + a)))) x))
    ∙ sym (Homotopy.π-compose (suc (homotopy-index s (suc k)))
        (transition (target-stage s (s + a)) ∘∙
          Coordinate.pointed-carry (cong stage (target-successor s (s + a))))
        (map s (suc (s + a))) x)
    ∙ cong (λ f → fst (πHom (suc (homotopy-index s (suc k))) f) x)
        (∘∙-assoc (transition (target-stage s (s + a)))
          (Coordinate.pointed-carry (cong stage (target-successor s (s + a))))
          (map s (suc (s + a))))
