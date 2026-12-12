{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalPrimitiveK4Comparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; cupH; pullH)
open import Hopf.BoundedKunnethEvaluation using (K; MapK)
import Hopf.CriticalPrimitiveDiagonal as Bottom
import Hopf.BoundedKunnethCohomologyBasis as Basis
import Hopf.BoundedKunnethSingleton as Singleton
import Hopf.BoundedKunnethExternal as External
import Hopf.BoundedKunnethSingletonExternal as SingletonExternal
import Hopf.CriticalPrimitiveBasis as Single
import Hopf.CriticalPrimitiveProduct as Product

ι4 : H 4 (typ (K 4))
ι4 = ST.∣ (λ x → x) ∣₂

private
  opaque
    basis-equivalent : isEquiv (Basis.At.L.sum (K 4) 4 1 (λ _ → ι4))
    basis-equivalent = Basis.At.PointedBasis.equivalent
      (Single.Singleton.basis (K 4) 4 (idfun∙ (K 4))
        (Bottom.At.rank 3) (Bottom.At.nonzero 3))

module Model = External.Model (K 4) 6 2 1 (λ _ → 2) (λ _ → 4)
  (λ _ → refl) (λ _ → ≤-refl) (λ _ → idfun∙ (K 4))

opaque
  comparison : Model.M.Comparison
  comparison = Singleton.At.comparison (K 4) 2 4 (1 , refl) (3 , refl) (isConnectedEM 4)
    (idfun∙ (K 4)) basis-equivalent

