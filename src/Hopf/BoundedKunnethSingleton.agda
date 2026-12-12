{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethSingleton where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.BoundedKunnethEvaluation using (K)
import Hopf.BoundedKunnethCohomologyBasis as Basis
import Hopf.BoundedKunnethCupBasis as Cup
import Hopf.BoundedKunnethHomotopy as Homotopy
import Hopf.BoundedKunnethExternal as External

module At (B : Pointed₀) (a q : ℕ) (positive : 1 ≤ a) (q-positive : 1 ≤ q)
  (connectedB : isConnected (suc q) (typ B)) (β : B →∙ K q)
  (equivalent : isEquiv (Basis.At.L.sum B q 1 (λ _ → ST.∣ β .fst ∣₂))) where
  private
    basis : Basis.At.PointedBasis B q
    Basis.At.PointedBasis.count basis = 1
    Basis.At.PointedBasis.β basis _ = β
    Basis.At.PointedBasis.equivalent basis = equivalent
    index : Iso (Fin 1) (Σ[ s ∈ Fin 1 ] Fin 1)
    index .Iso.fun _ = fz , fz
    index .Iso.inv _ = fz
    index .Iso.sec (fz , fz) = refl
    index .Iso.ret fz = refl
    unique : ∀ (s t : Fin 1) → s ≡ t
    unique fz fz = refl
    module C = Cup.At B 1 a (a +' q) 1 (λ _ → a) (λ _ → q)
      (λ _ → ≤-refl) (λ _ → positive) (λ _ → q-positive)
      (λ s t _ → unique s t) (λ _ → refl) (λ _ → basis) (isoToEquiv index)
    upper : a ≤ a + 0
    upper = subst (a ≤_) (sym (+-zero a)) ≤-refl
    module F = Homotopy.At B (a +' q) a q 0 1 positive connectedB
      (+'≡+ a q ∙ sym (+-zero (a + q)))
      (λ _ → a) (λ _ → q) (λ _ → refl) (λ _ → ≤-refl) (λ _ → upper) (λ _ → β)
    tests : F.SphereTests
    tests k lo hi = subst
      (λ n → isEquiv (ST.map {A = S₊∙ n →∙ C.M.Coordinates} (C.M.cup-model ∘∙_)))
      (≤-antisym lo (subst (suc k ≤_) (+-zero a) hi)) (C.Row.equivalent fz)

  module Model = External.Model B (a +' q) a 1 (λ _ → a) (λ _ → q)
    (λ _ → refl) (λ _ → ≤-refl) (λ _ → β)

  opaque
    comparison : Model.M.Comparison
    comparison = F.compare tests
