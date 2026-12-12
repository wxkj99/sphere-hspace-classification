{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethSingletonExternal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; cupH; pullH)
open import Hopf.BoundedKunnethEvaluation using (K; MapK)
import Hopf.BoundedKunnethExternal as External

module At (B : Pointed₀) (a q N : ℕ) (degree : a +' q ≡ N) (β : B →∙ K q) where
  module Model = External.Model B N a 1 (λ _ → a) (λ _ → q)
    (λ _ → degree) (λ _ → ≤-refl) (λ _ → β)

  module Apply (comparison : Model.M.Comparison) (A : Pointed₀)
    (connectedA : isConnected (suc a) (typ A)) where
    opaque
      decompose : (f : A →∙ MapK B N)
        → Σ[ c ∈ H a (typ A) ]
          (ST.∣ (λ ab → f .fst (ab .fst) .fst (ab .snd)) ∣₂
            ≡ subst (λ d → H d (typ A × typ B)) degree
              (cupH a q (pullH a fst c) (pullH q snd ST.∣ β .fst ∣₂)))
      decompose f = α fz , External.Model.Decompose.class-formula
        B N a 1 (λ _ → a) (λ _ → q) (λ _ → degree) (λ _ → ≤-refl)
        (λ _ → β) comparison A connectedA f ∙ E.rUnitₕ N term
        where
        α : Fin 1 → H a (typ A)
        α = External.Model.Decompose.coefficient
          B N a 1 (λ _ → a) (λ _ → q) (λ _ → degree) (λ _ → ≤-refl)
          (λ _ → β) comparison A connectedA f
        term : H N (typ A × typ B)
        term = subst (λ d → H d (typ A × typ B)) degree
          (cupH a q (pullH a fst (α fz)) (pullH q snd ST.∣ β .fst ∣₂))
