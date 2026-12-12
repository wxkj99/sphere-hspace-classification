{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadLongUpperCorner where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadLongLifting as Long
import Hopf.StableRecognitionWhiteheadLifting as Lifting
import Hopf.StableRecognitionSmashConnectivity as Smash

module At (A : Type) (M N a b t : ℕ) where
  private
    module C = Cube.At A M N a b t

  height : ℕ
  height = t + (t + (a + b))

  upper-space : Pointed₀
  upper-space = C.P.Target.space∙ height

  upper-degree : (t + a) + (t + b) ≡ height
  upper-degree = sym (+-assoc t a (t + b)) ∙ cong (t +_) C.right-degree

  connected : isConnected (suc height) (typ C.U.Domain)
  connected = subst (λ h → isConnected (suc h) (typ C.U.Domain)) upper-degree
    (Smash.smash-connected (t + a) (t + b) _ _
      (C.P.Left.connected (t + a)) (C.P.Right.connected (t + b)))

  r : upper-space →∙ C.C₁
  r = Long.At.strict-down C.U.Domain C.Z (t + (a + b)) t

  post : (C.U.Domain →∙ upper-space) ≃ (C.U.Domain →∙ C.C₁)
  post = Long.At.strict-post-equivalence C.U.Domain C.Z (t + (a + b)) t connected

  private
    corner : fiber (fst post) (C.μ₁₀ ∘∙ C.av)
    corner = fst (equiv-proof (snd post) (C.μ₁₀ ∘∙ C.av))

  μ₁₁ : C.U.Domain →∙ upper-space
  μ₁₁ = fst corner

  e₁₁v : r ∘∙ μ₁₁ ≡ C.μ₁₀ ∘∙ C.av
  e₁₁v = snd corner

  -- Both upper faces now have this one common source.  Their difference
  -- is exactly the already specified H, not an independently chosen face.
  e₁₁h : r ∘∙ μ₁₁ ≡ C.μ₀₁ ∘∙ C.bh
  e₁₁h = e₁₁v ∙ C.H

  face-coherence : e₁₁h ≡ e₁₁v ∙ C.H
  face-coherence = refl

  private
    module U = Lifting.Lifting C.U.Domain C.Z height connected

  forget : (C.U.Domain →∙ upper-space) → C.U.Domain →∙ C.Z
  forget = U.forget

  opaque
    upper-projects : forget μ₁₁ ≡ C.U.ordinary
    upper-projects = ⋀→∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM (M + N)))
      (λ u v → funExt λ x →
        cong (λ f → fst (fst f (inr (u , v))) x) e₁₁v
        ∙ cong (λ f → fst f (inr (u , fst C.j v)) x) C.left-projects)

  ordinary-data : fiber forget C.U.ordinary
  ordinary-data = μ₁₁ , upper-projects

  unique-ordinary-lift : isContr (fiber forget C.U.ordinary)
  unique-ordinary-lift = U.unique-lift C.U.ordinary
