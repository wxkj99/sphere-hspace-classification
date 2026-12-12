{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedRootTransitions where

-- Flatten the actual nested D-images to literal finite composites of
-- the original i-maps. Every coordinate transport is retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionFiniteComparison using (Injective)
open import Hopf.StableRecognitionDerivedIndices using (target-stage; source-stage; homotopy-index)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionLinearCoordinateComposition as Composition

target-successor : (s a : ℕ) → target-stage s (suc a) ≡ suc (target-stage s a)
target-successor zero a = refl
target-successor (suc s) a = cong (target-stage s) (+-suc s a)
  ∙ target-successor s (s + a)

module Roots {ℓ : Level} {R : Ring ℓ} (C : Indexed.IndexedCouple R zero) where
  module O = Indexed.IndexedCouple C
  module S (s : ℕ) = Indexed.IndexedCouple (Indexed.iterate s C)
  module N (s : ℕ) = Indexed.At (Indexed.iterate s C)
  module Coordinates = Composition.Over {R = R}

  Target Source : (s a k : ℕ) → LeftModule R ℓ
  Target s a k = O.D (target-stage s a) (homotopy-index s k)
  Source s a k = O.D (source-stage s a) (homotopy-index s k)

  inclusion : (s a k : ℕ) → LeftModuleHom (S.D s a k) (Target s a k)
  inclusion zero a k = idLeftModuleHom (O.D a k)
  inclusion (suc s) a k = compLeftModuleHom (N.Im.inclusion s (s + a) (suc k))
    (inclusion s (s + a) (suc k))

  cover : (s a k : ℕ) → LeftModuleHom (Source s a k) (S.D s a k)
  cover zero a k = idLeftModuleHom (O.D a k)
  cover (suc s) a k = compLeftModuleHom (cover s (suc (s + a)) (suc k))
    (N.Im.factor s (s + a) (suc k))

  inclusion-injective : (s a k : ℕ) → Injective (fst (inclusion s a k))
  inclusion-injective zero a k x y p = p
  inclusion-injective (suc s) a k x y p = N.Im.path s (s + a) (suc k)
    (inclusion-injective s (s + a) (suc k) (fst x) (fst y) p)

  cover-onto : (s a k : ℕ) → isSurjection (fst (cover s a k))
  cover-onto zero a k x = PT.∣ x , refl ∣₁
  cover-onto (suc s) a k x = PT.rec PT.isPropPropTrunc
    (λ { (y , py) → PT.map
      (λ { (z , pz) → z , cong (fst (N.Im.factor s (s + a) (suc k))) pz ∙ py })
      (cover-onto s (suc (s + a)) (suc k) y) }) (N.Im.onto s (s + a) (suc k) x)

  target-coordinate : (s a k : ℕ)
    → Target s (suc a) k ≡ O.D (suc (target-stage s a)) (homotopy-index s k)
  target-coordinate s a k = cong (λ t → O.D t (homotopy-index s k)) (target-successor s a)

  inclusion-i : (s a k : ℕ) (x : fst (S.D s (suc a) k))
    → fst (inclusion s a k) (fst (S.i s a k) x)
      ≡ fst (O.i (target-stage s a) (homotopy-index s k))
          (Coordinates.move (target-coordinate s a k) (fst (inclusion s (suc a) k) x))
  inclusion-i zero a k x = sym (cong (fst (O.i a k))
    (Coordinates.as-subst refl x
      ∙ substRefl {B = λ (M : LeftModule R ℓ) → fst M} {x = O.D (suc a) k} x))
  inclusion-i (suc s) a k x = inclusion-i s (s + a) (suc k)
      (fst (fst (LinearIso.forward coordinate) x))
    ∙ cong (fst (O.i (target-stage s (s + a)) (homotopy-index s (suc k))))
      (cong (Coordinates.move (target-coordinate s (s + a) (suc k))) natural
        ∙ Coordinates.composite
            (cong (λ b → Target s b (suc k)) (+-suc s a))
            (target-coordinate s (s + a) (suc k))
            (fst (inclusion (suc s) (suc a) k) x)
        ∙ cong (λ p → Coordinates.move p (fst (inclusion (suc s) (suc a) k) x))
            (sym (cong-∙ (λ t → O.D t (homotopy-index s (suc k)))
              (cong (target-stage s) (+-suc s a)) (target-successor s (s + a)))))
    where
    coordinate = N.step-coordinate s a k
    image-to-root : (b : ℕ) → LeftModuleHom (N.Im.image-module s b (suc k)) (Target s b (suc k))
    image-to-root b = compLeftModuleHom (N.Im.inclusion s b (suc k)) (inclusion s b (suc k))
    module Natural = Reindex (λ b → N.Im.image-module s b (suc k))
      (λ b → Target s b (suc k)) image-to-root

    natural : fst (inclusion s (suc (s + a)) (suc k))
        (fst (fst (LinearIso.forward coordinate) x))
      ≡ Coordinates.move (cong (λ b → Target s b (suc k)) (+-suc s a))
          (fst (inclusion (suc s) (suc a) k) x)
    natural = Natural.forward-natural (+-suc s a) x

  -- This recursive map consists only of original i-maps and their
  -- actual Nat coordinate isomorphisms; no derived i occurs in it.
  transition : (s a k : ℕ) → LeftModuleHom (Source s a k) (Target s a k)
  transition zero a k = idLeftModuleHom (O.D a k)
  transition (suc s) a k = compLeftModuleHom (transition s (suc (s + a)) (suc k))
    (compLeftModuleHom (LinearIso.forward (path-iso (target-coordinate s (s + a) (suc k))))
      (O.i (target-stage s (s + a)) (homotopy-index s (suc k))))

  cover-value : (s a k : ℕ) (x : fst (Source s a k))
    → fst (inclusion s a k) (fst (cover s a k) x) ≡ fst (transition s a k) x
  cover-value zero a k x = refl
  cover-value (suc s) a k x = inclusion-i s (s + a) (suc k)
      (fst (cover s (suc (s + a)) (suc k)) x)
    ∙ cong (λ z → fst (O.i (target-stage s (s + a)) (homotopy-index s (suc k)))
        (Coordinates.move (target-coordinate s (s + a) (suc k)) z))
      (cover-value s (suc (s + a)) (suc k) x)
