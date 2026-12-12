{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadLongPairingCube where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivCong)
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumRight; suc-≤-suc; ≤-+ˡ)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙→refl_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.BoundedKunnethHomotopyGroups as Connectivity
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadPairing as Pairing
import Hopf.StableRecognitionWhiteheadLifting as Lifting
import Hopf.StableRecognitionWhiteheadLongLifting as Long
import Hopf.StableRecognitionWhiteheadLongLayers as Layers
import Hopf.StableRecognitionSmashConnectivity as Smash
import Hopf.StableRecognitionRelativePairingTarget as Relative

-- All finite lengths t are allowed.  The structure map is explicitly
-- identified with a composite of the original tower transitions.
module At (A : Type) (M N a b t : ℕ) where
  module P = Pairing.At A M N a b
  module V = Pairing.At A M N (t + a) b
  module W = Pairing.At A M N a (t + b)
  module U = Pairing.At A M N (t + a) (t + b)

  c : ℕ
  c = a + b

  Z : Pointed₀
  Z = Mapping.Mapping A (M + N)

  C₀ C₁ : Pointed₀
  C₀ = P.Target.space∙ c
  C₁ = P.Target.space∙ (t + c)

  module LeftLong = Long.At (Mapping.Mapping A M) (Mapping.Mapping A M)
  module RightLong = Long.At (Mapping.Mapping A N) (Mapping.Mapping A N)
  module TargetLong = Long.At U.Domain Z

  i : P.Left.space∙ (t + a) →∙ P.Left.space∙ a
  i = LeftLong.strict-down a t

  j : P.Right.space∙ (t + b) →∙ P.Right.space∙ b
  j = RightLong.strict-down b t

  s : C₁ →∙ C₀
  s = TargetLong.strict-down c t

  α : V.Domain →∙ P.Domain
  α = fst i ⋀∙→refl idfun (typ (P.Right.space∙ b))

  β : W.Domain →∙ P.Domain
  β = idfun (typ (P.Left.space∙ a)) ⋀∙→refl fst j

  av : U.Domain →∙ V.Domain
  av = idfun (typ (P.Left.space∙ (t + a))) ⋀∙→refl fst j

  bh : U.Domain →∙ W.Domain
  bh = fst i ⋀∙→refl idfun (typ (P.Right.space∙ (t + b)))

  input-interchange : (z : typ U.Domain) → fst α (fst av z) ≡ fst β (fst bh z)
  input-interchange (inl _) = refl
  input-interchange (inr _) = refl
  input-interchange (push (inl _) _) = refl
  input-interchange (push (inr _) _) = refl
  input-interchange (push (push _ _) _) = refl

  δ : α ∘∙ av ≡ β ∘∙ bh
  fst (δ r) z = input-interchange z r
  snd (δ r) = refl ∙ refl

  left-degree : (t + a) + b ≡ t + c
  left-degree = sym (+-assoc t a b)

  right-degree : a + (t + b) ≡ t + c
  right-degree = +-assoc a t b ∙ cong (_+ b) (+-comm a t) ∙ left-degree

  left-connected : isConnected (suc (t + c)) (typ V.Domain)
  left-connected = subst (λ n → isConnected (suc n) (typ V.Domain)) left-degree
    (Smash.smash-connected (t + a) b _ _
      (P.Left.connected (t + a)) (P.Right.connected b))

  right-connected : isConnected (suc (t + c)) (typ W.Domain)
  right-connected = subst (λ n → isConnected (suc n) (typ W.Domain)) right-degree
    (Smash.smash-connected a (t + b) _ _
      (P.Left.connected a) (P.Right.connected (t + b)))

  module LeftLift = Lifting.Lifting V.Domain Z (t + c) left-connected
  module RightLift = Lifting.Lifting W.Domain Z (t + c) right-connected

  μ₀₀ : P.Domain →∙ C₀
  μ₀₀ = P.pairing

  μ₁₀ : V.Domain →∙ C₁
  μ₁₀ = fst (fst (LeftLift.unique-lift V.ordinary))

  μ₀₁ : W.Domain →∙ C₁
  μ₀₁ = fst (fst (RightLift.unique-lift W.ordinary))

  left-projects : LeftLift.forget μ₁₀ ≡ V.ordinary
  left-projects = snd (fst (LeftLift.unique-lift V.ordinary))

  right-projects : RightLift.forget μ₀₁ ≡ W.ordinary
  right-projects = snd (fst (RightLift.unique-lift W.ordinary))

  module LeftLow = Lifting.Lifting V.Domain Z c
    (Connectivity.weaken (suc-≤-suc (≤SumRight {n = c} {k = t})) left-connected)
  module RightLow = Lifting.Lifting W.Domain Z c
    (Connectivity.weaken (suc-≤-suc (≤SumRight {n = c} {k = t})) right-connected)

  projected-left : LeftLow.forget (s ∘∙ μ₁₀)
    ≡ LeftLow.forget (μ₀₀ ∘∙ α)
  projected-left = ⋀→∙Homogeneous≡
    (isHomogeneousPi (λ _ → isHomogeneousEM (M + N)))
    (λ u v → funExt λ x → cong (λ f → fst f (inr (u , v)) x) left-projects
      ∙ sym (P.product-value (fst i u) v x))

  projected-right : RightLow.forget (s ∘∙ μ₀₁)
    ≡ RightLow.forget (μ₀₀ ∘∙ β)
  projected-right = ⋀→∙Homogeneous≡
    (isHomogeneousPi (λ _ → isHomogeneousEM (M + N)))
    (λ u v → funExt λ x → cong (λ f → fst f (inr (u , v)) x) right-projects
      ∙ sym (P.product-value u (fst j v) x))

  e₁₀-with-projection : fiber
    (cong {x = s ∘∙ μ₁₀} {y = μ₀₀ ∘∙ α} LeftLow.forget) projected-left
  e₁₀-with-projection = fst
    (LeftLow.unique-path-lift (s ∘∙ μ₁₀) (μ₀₀ ∘∙ α) projected-left)

  e₀₁-with-projection : fiber
    (cong {x = s ∘∙ μ₀₁} {y = μ₀₀ ∘∙ β} RightLow.forget) projected-right
  e₀₁-with-projection = fst
    (RightLow.unique-path-lift (s ∘∙ μ₀₁) (μ₀₀ ∘∙ β) projected-right)

  e₁₀ : s ∘∙ μ₁₀ ≡ μ₀₀ ∘∙ α
  e₁₀ = fst e₁₀-with-projection

  e₀₁ : s ∘∙ μ₀₁ ≡ μ₀₀ ∘∙ β
  e₀₁ = fst e₀₁-with-projection

  module Faces = Relative.Faces av bh α β μ₁₀ μ₀₁ μ₀₀ s δ e₁₀ e₀₁

  private
    high-bound : t + c ≤ (t + a) + (t + b)
    high-bound = subst (_≤ (t + a) + (t + b)) left-degree
      (≤-+ˡ {k = t + a} (≤SumRight {n = b} {k = t}))

    high-connected : isConnected (suc (t + c)) (typ U.Domain)
    high-connected = Connectivity.weaken (suc-≤-suc high-bound)
      (Smash.smash-connected (t + a) (t + b) _ _
        (P.Left.connected (t + a)) (P.Right.connected (t + b)))

  H-with-cube : fiber
    (cong {x = μ₁₀ ∘∙ av} {y = μ₀₁ ∘∙ bh} (λ f → s ∘∙ f)) Faces.bottom
  H-with-cube = fst (equiv-proof (isEquivCong
    (TargetLong.strict-post-equivalence c t high-connected)) Faces.bottom)

  H : μ₁₀ ∘∙ av ≡ μ₀₁ ∘∙ bh
  H = fst H-with-cube

  cube : cong (λ f → s ∘∙ f) H ≡ Faces.bottom
  cube = snd H-with-cube

  module TargetLayer = Layers.At Z c t
  module Actual = Faces.Completed H cube TargetLayer.homogeneous
  open Actual public using (relative-target)
