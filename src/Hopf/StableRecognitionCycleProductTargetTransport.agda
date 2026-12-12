{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionCycleProductTargetTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)

module At {ℓ ℓ' : Level} {R : Ring ℓ} {I : Type ℓ'}
  {A B ZA ZB OA OB : LeftModule R ℓ}
  (C Z O : I → LeftModule R ℓ)
  (representative : (i : I) → LeftModuleHom (C i) (Z i))
  (inclusion : (i : I) → LeftModuleHom (Z i) (O i))
  (u : LeftModuleHom A ZA) (v : LeftModuleHom B ZB)
  (ia : LeftModuleHom ZA OA) (ib : LeftModuleHom ZB OB)
  {c d : I} (path : c ≡ d)
  (raw : Bilinear {R = R} A B (C c))
  (old-initial : Bilinear {R = R} OA OB (O c))
  (old-product : Bilinear {R = R} ZA ZB (Z c))
  (old-representatives : ∀ x y → Bilinear.value old-product (fst u x) (fst v y)
    ≡ fst (representative c) (Bilinear.value raw x y))
  (old-underlying : ∀ x y → fst (inclusion c) (Bilinear.value old-product x y)
    ≡ Bilinear.value old-initial (fst ia x) (fst ib y)) where
  private
    module Rep = Reindex {R = R} C Z representative
    module Inc = Reindex {R = R} Z O inclusion

  raw-coordinate : LinearIso {R = R} (C c) (C d)
  raw-coordinate = path-iso (cong C path)
  cycle-coordinate : LinearIso {R = R} (Z c) (Z d)
  cycle-coordinate = path-iso (cong Z path)
  root-coordinate : LinearIso {R = R} (O c) (O d)
  root-coordinate = path-iso (cong O path)

  raw-product : Bilinear {R = R} A B (C d)
  raw-product = postcompose raw (LinearIso.forward raw-coordinate)
  initial : Bilinear {R = R} OA OB (O d)
  initial = postcompose old-initial (LinearIso.forward root-coordinate)
  product : Bilinear {R = R} ZA ZB (Z d)
  product = postcompose old-product (LinearIso.forward cycle-coordinate)

  on-representatives : ∀ x y → Bilinear.value product (fst u x) (fst v y)
    ≡ fst (representative d) (Bilinear.value raw-product x y)
  on-representatives x y = cong (fst (LinearIso.forward cycle-coordinate)) (old-representatives x y)
    ∙ sym (Rep.forward-natural path (Bilinear.value raw x y))

  underlying-product : ∀ x y → fst (inclusion d) (Bilinear.value product x y)
    ≡ Bilinear.value initial (fst ia x) (fst ib y)
  underlying-product x y = Inc.forward-natural path (Bilinear.value old-product x y)
    ∙ cong (fst (LinearIso.forward root-coordinate)) (old-underlying x y)

  restriction : ∀ x y
    → fst (inclusion d) (fst (representative d) (Bilinear.value raw-product x y))
      ≡ Bilinear.value initial (fst ia (fst u x)) (fst ib (fst v y))
  restriction x y = sym (cong (fst (inclusion d)) (on-representatives x y))
    ∙ underlying-product (fst u x) (fst v y)
