{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadLongLayers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Fiberwise using (fibers-total)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.HITs.Truncation as Tr
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLongLifting as Long
import Hopf.StableRecognitionWhiteheadLayers as Layers

module At (Y : Pointed₀) (a t : ℕ) where
  module W = Tower.At Y
  module L = Long.At Y Y

  High Low : Type
  High = Tr.∥ typ Y ∥ (suc (t + a))
  Low = Tr.∥ typ Y ∥ (suc a)

  high-point : High
  high-point = Tr.∣ pt Y ∣ₕ

  low-point : Low
  low-point = Tr.∣ pt Y ∣ₕ

  long-map : W.space∙ (t + a) →∙ W.space∙ a
  long-map = L.strict-down a t

  Layer : Pointed₀
  Layer = fiber∙ long-map

  Difference : Type
  Difference = fiber (L.trunc-down a t) low-point

  difference-point : Difference
  difference-point = high-point , refl

  private
    UpperPath : typ Y → Type
    UpperPath y = Path High (Tr.∣ y ∣ₕ) high-point

    LowerPath : typ Y → Type
    LowerPath y = Path Low (Tr.∣ y ∣ₕ) low-point

    path-map : (y : typ Y) → UpperPath y → LowerPath y
    path-map y = cong (L.trunc-down a t)

    at-point : Iso (typ Layer)
      (fiber (cong {x = high-point} {y = high-point} (L.trunc-down a t)) refl)
    at-point = fibers-total UpperPath LowerPath path-map

    at-point-preserves : Iso.fun at-point (pt Layer) ≡ (refl , refl)
    at-point-preserves = JRefl
      (λ (z : Σ (typ Y) LowerPath) _ → fiber (path-map (fst z)) (snd z))
      (refl , refl)

  coordinateIso : Iso (typ Layer) (difference-point ≡ difference-point)
  coordinateIso = compIso at-point (Layers.loop-fiberIso (L.trunc-down a t) high-point)

  coordinate-point : Iso.fun coordinateIso (pt Layer) ≡ refl
  coordinate-point = cong
    (Iso.fun (Layers.loop-fiberIso (L.trunc-down a t) high-point)) at-point-preserves

  coordinate : Layer ≃∙ ((difference-point ≡ difference-point) , refl)
  coordinate = isoToEquiv coordinateIso , coordinate-point

  homogeneous : isHomogeneous Layer
  homogeneous = subst isHomogeneous (sym (ua∙ (fst coordinate) (snd coordinate)))
    (isHomogeneousPath Difference refl)

  literal-fiber : fiber∙ (L.down a t) ≃∙ Layer
  literal-fiber = Layers-equality
    (sym (cong fiber∙ (L.strict-normalization a t)))
    where
    Layers-equality : {P Q : Pointed₀} → P ≡ Q → P ≃∙ Q
    Layers-equality {P} = J (λ Q _ → P ≃∙ Q) (idEquiv (typ P) , refl)
