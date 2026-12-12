{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedRootPathCoherence where

-- The two successive target transports are the transport along their
-- actual Nat stage path, not an unspecified module automorphism.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; cong-∙)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Algebra.Ring
open import Hopf.StableRecognitionDerivedIndices using (target-stage; source-stage; homotopy-index)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedRootCycleCoordinates as RootAPI
import Hopf.StableRecognitionIndexedRootInitialCoordinates as InitialAPI

target-path : (s a : ℕ)
  → target-stage s (suc (s + a)) ≡ suc (source-stage s a)
target-path zero a = refl
target-path (suc s) a = cong (target-stage s) (+-suc s (suc (s + a)))
  ∙ target-path s (suc (s + a))

module Coherence {ℓ : Level} {R : Ring ℓ} (C : Indexed.IndexedCouple R zero) where
  module Root = RootAPI.Coordinates C
  module Initial = InitialAPI.Coordinates C

  target-composite : (s a k : ℕ)
    → Root.target-coordinate s a k ∙ Initial.target s a k
      ≡ cong (λ t → Root.Raw.O.D t (homotopy-index s k)) (target-path s a)
  target-composite zero a k = sym (rUnit refl)
  target-composite (suc s) a k =
    sym (assoc head (Root.target-coordinate s c (suc k)) (Initial.target s c (suc k)))
    ∙ cong (head ∙_) (target-composite s c (suc k))
    ∙ sym (cong-∙ (λ t → Root.Raw.O.D t (homotopy-index s (suc k)))
        (cong (target-stage s) (+-suc s c)) (target-path s c))
    where
    c = suc (s + a)
    head = cong (λ b → Root.Root.Target s b (suc k)) (+-suc s c)
