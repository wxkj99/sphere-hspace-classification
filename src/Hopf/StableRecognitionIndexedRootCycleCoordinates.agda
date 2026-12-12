{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedRootCycleCoordinates where

-- Identify the cycle and boundary conditions with actual finite
-- composites of original transitions, with every coordinate explicit.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedCycleData as Data
import Hopf.StableRecognitionIndexedRootTransitions as Roots

module Coordinates {ℓ : Level} {R : Ring ℓ} (C : Indexed.IndexedCouple R zero) where
  module Raw = Data.Data C
  module Root = Roots.Roots C
  module Move = Root.Coordinates

  source-coordinate : (s a k : ℕ) → Raw.Source s a k ≡ Root.Source s a (suc k)
  source-coordinate zero a k = refl
  source-coordinate (suc s) a k = source-coordinate s (suc (s + a)) (suc k)

  j-cover-coordinate : (s a k : ℕ) (x : fst (Raw.Source s a k))
    → fst (Root.cover s a (suc k)) (Move.move (source-coordinate s a k) x)
      ≡ fst (Raw.j-cover s a k) x
  j-cover-coordinate zero a k x = cong (λ e → fst (LinearIso.forward e) x)
    (path-iso-refl (Raw.Source zero a k))
  j-cover-coordinate (suc s) a k x = cong (fst (Raw.N.Im.factor s (s + a) (suc (suc k))))
    (j-cover-coordinate s (suc (s + a)) (suc k) x)

  target-coordinate : (s a k : ℕ)
    → Root.Target s (suc (s + a)) k ≡ Raw.Target s a k
  target-coordinate zero a k = refl
  target-coordinate (suc s) a k =
    cong (λ b → Root.Target s b (suc k)) (+-suc s (suc (s + a)))
    ∙ target-coordinate s (suc (s + a)) (suc k)

  k-inclusion-coordinate : (s a k : ℕ) (x : fst (Raw.S.D s (suc (s + a)) k))
    → fst (Raw.k-inclusion s a k) x
      ≡ Move.move (target-coordinate s a k) (fst (Root.inclusion s (suc (s + a)) k) x)
  k-inclusion-coordinate zero a k x = sym (cong (λ e → fst (LinearIso.forward e) x)
    (path-iso-refl (Raw.Target zero a k)))
  k-inclusion-coordinate (suc s) a k x =
    k-inclusion-coordinate s c (suc k) (fst (fst (LinearIso.forward coordinate) x))
    ∙ cong (Move.move (target-coordinate s c (suc k))) natural
    ∙ Move.composite (cong (λ b → Root.Target s b (suc k)) (+-suc s c))
        (target-coordinate s c (suc k))
        (fst (Root.inclusion (suc s) (suc (suc s + a)) k) x)
    where
    c = suc (s + a)
    coordinate = Raw.N.step-coordinate s c k
    image-to-root : (b : ℕ) → LeftModuleHom (Raw.N.Im.image-module s b (suc k))
      (Root.Target s b (suc k))
    image-to-root b = compLeftModuleHom (Raw.N.Im.inclusion s b (suc k)) (Root.inclusion s b (suc k))
    module Natural = Reindex (λ b → Raw.N.Im.image-module s b (suc k))
      (λ b → Root.Target s b (suc k)) image-to-root

    natural : fst (Root.inclusion s (suc (s + c)) (suc k))
        (fst (fst (LinearIso.forward coordinate) x))
      ≡ Move.move (cong (λ b → Root.Target s b (suc k)) (+-suc s c))
          (fst (Root.inclusion (suc s) (suc (suc s + a)) k) x)
    natural = Natural.forward-natural (+-suc s c) x

  boundary-transition : (s a k : ℕ)
    → LeftModuleHom (Raw.Source s a k) (Root.Target s a (suc k))
  boundary-transition s a k = compLeftModuleHom
    (LinearIso.forward (path-iso (source-coordinate s a k))) (Root.transition s a (suc k))

  boundary-value : (s a k : ℕ) (x : fst (Raw.Source s a k))
    → fst (Root.inclusion s a (suc k)) (fst (Raw.j-cover s a k) x)
      ≡ fst (boundary-transition s a k) x
  boundary-value s a k x = cong (fst (Root.inclusion s a (suc k)))
      (sym (j-cover-coordinate s a k x))
    ∙ Root.cover-value s a (suc k) (Move.move (source-coordinate s a k) x)

  cycle-transition : (s a k : ℕ)
    → LeftModuleHom (Root.Source s (suc (s + a)) k) (Raw.Target s a k)
  cycle-transition s a k = compLeftModuleHom (Root.transition s (suc (s + a)) k)
    (LinearIso.forward (path-iso (target-coordinate s a k)))

  cycle-value : (s a k : ℕ) (x : fst (Root.Source s (suc (s + a)) k))
    → fst (Raw.k-inclusion s a k) (fst (Root.cover s (suc (s + a)) k) x)
      ≡ fst (cycle-transition s a k) x
  cycle-value s a k x = k-inclusion-coordinate s a k (fst (Root.cover s (suc (s + a)) k) x)
    ∙ cong (Move.move (target-coordinate s a k)) (Root.cover-value s (suc (s + a)) k x)

  boundary-kernel : (s a k : ℕ) (x : fst (Raw.Source s a k))
    → (fst (Raw.j-cover s a k) x ≡ LeftModuleStr.0m (snd (Raw.S.D s a (suc k))))
      ≃ (fst (boundary-transition s a k) x ≡ LeftModuleStr.0m (snd (Root.Target s a (suc k))))
  boundary-kernel s a k x = propBiimpl→Equiv
    (LeftModuleStr.is-set (snd (Raw.S.D s a (suc k))) _ _)
    (LeftModuleStr.is-set (snd (Root.Target s a (suc k))) _ _)
    (λ vanishes → sym (boundary-value s a k x)
      ∙ cong (fst (Root.inclusion s a (suc k))) vanishes
      ∙ IsLeftModuleHom.pres0 (snd (Root.inclusion s a (suc k))))
    (λ vanishes → Root.inclusion-injective s a (suc k) _ _
      (boundary-value s a k x ∙ vanishes
        ∙ sym (IsLeftModuleHom.pres0 (snd (Root.inclusion s a (suc k))))))

  cycle-image : (s a k : ℕ) (x : fst (Raw.Middle s a k))
    → PT.∥ fiber (fst (Raw.k-inclusion s a k)) (fst (Raw.root-k s a k) x) ∥₁
      ≃ PT.∥ fiber (fst (cycle-transition s a k)) (fst (Raw.root-k s a k) x) ∥₁
  cycle-image s a k x = propBiimpl→Equiv PT.isPropPropTrunc PT.isPropPropTrunc
    (PT.rec PT.isPropPropTrunc (λ { (y , py) → PT.map
      (λ { (z , pz) → z , sym (cycle-value s a k z)
        ∙ cong (fst (Raw.k-inclusion s a k)) pz ∙ py })
      (Root.cover-onto s (suc (s + a)) k y) }))
    (PT.map (λ { (z , pz) → fst (Root.cover s (suc (s + a)) k) z , cycle-value s a k z ∙ pz }))
