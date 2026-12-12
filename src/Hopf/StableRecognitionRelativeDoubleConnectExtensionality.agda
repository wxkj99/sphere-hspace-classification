{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeDoubleConnectExtensionality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀∙_; _⋀→∙_; ⋀comm→∙; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionRelativeConnectExtensionality as Ext

module At (A : Pointed₀) (B : Type) (f : typ A → B)
  (C : Pointed₀) (D : Type) (g : typ C → D) (Z : Pointed₀)
  (n m : ℕ)
  (connected-left : isConnected (suc n) (typ A))
  (truncated-left : isOfHLevel n (fiber∙ (g , refl) →∙ Ω Z))
  (connected-right : isConnected (suc m) (typ C))
  (truncated-right : isOfHLevel m (Ω (B , f (pt A)) →∙ Ω Z)) where

  module F = Boundary.Strict (typ A) B (pt A) f
  module G = Boundary.Strict (typ C) D (pt C) g
  module L = Ext.At A B f (fiber∙ G.arrow) Z n connected-left truncated-left
  module R = Ext.At C D g (Ω (B , f (pt A))) Z m connected-right truncated-right

  maps : (h k : fiber∙ F.arrow ⋀∙ fiber∙ G.arrow →∙ Ω Z)
    → h ∘∙ (F.simple ⋀→∙ G.simple) ≡ k ∘∙ (F.simple ⋀→∙ G.simple)
    → h ≡ k
  maps h k input = L.maps h k
    (⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ p y →
      cong (λ h → fst h (inr (y , p))) second-variable)
    where
    h' k' : fiber∙ G.arrow ⋀∙ Ω (B , f (pt A)) →∙ Ω Z
    h' = (h ∘∙ (F.simple ⋀→∙ idfun∙ (fiber∙ G.arrow))) ∘∙ ⋀comm→∙
    k' = (k ∘∙ (F.simple ⋀→∙ idfun∙ (fiber∙ G.arrow))) ∘∙ ⋀comm→∙

    second-variable : h' ≡ k'
    second-variable = R.maps h' k'
      (⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ q p →
        cong (λ h → fst h (inr (p , q))) input)
