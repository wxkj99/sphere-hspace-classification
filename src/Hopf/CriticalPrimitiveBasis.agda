{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalPrimitiveBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H)
open import Hopf.BoundedKunnethEvaluation using (K)
import Hopf.BoundedKunnethCohomologyBasis as Basis

module Binary {C : Type} (z u : C)
  (rank : (x : C) → (x ≡ z) ⊎ (x ≡ u)) (nonzero : ¬ u ≡ z) where
  scalar : Bool → C
  scalar false = z
  scalar true = u
  private
    choose : ∀ x → (x ≡ z) ⊎ (x ≡ u) → Bool
    choose x (inl _) = false
    choose x (inr _) = true
    represents : ∀ x (r : (x ≡ z) ⊎ (x ≡ u)) → scalar (choose x r) ≡ x
    represents x (inl p) = sym p
    represents x (inr p) = sym p
    injective : ∀ b c → scalar b ≡ scalar c → b ≡ c
    injective false false p = refl
    injective false true p = Empty.rec (nonzero (sym p))
    injective true false p = Empty.rec (nonzero p)
    injective true true p = refl
  equivalence : Iso Bool C
  equivalence .Iso.fun = scalar
  equivalence .Iso.inv x = choose x (rank x)
  equivalence .Iso.sec x = represents x (rank x)
  equivalence .Iso.ret b = injective _ b (represents (scalar b) (rank (scalar b)))

bits-one : Iso (Fin 1 → Bool) Bool
bits-one .Iso.fun v = v fz
bits-one .Iso.inv b _ = b
bits-one .Iso.sec b = refl
bits-one .Iso.ret v = funExt λ { fz → refl ; (fs ()) }

module Singleton (X : Pointed₀) (n : ℕ) (β : X →∙ K n)
  (rank : (x : H n (typ X)) → (x ≡ E.0ₕ n) ⊎ (x ≡ ST.∣ β .fst ∣₂))
  (nonzero : ¬ ST.∣ β .fst ∣₂ ≡ E.0ₕ n) where
  private
    module C = Basis.At X n
    module B = Binary (E.0ₕ n) ST.∣ β .fst ∣₂ rank nonzero
    linear : (Fin 1 → Bool) → H n (typ X)
    linear = C.L.sum 1 (λ _ → ST.∣ β .fst ∣₂)
    agrees : ∀ v → linear v ≡ B.scalar (v fz)
    agrees v = choose (v fz)
      where
      choose : ∀ b → C.L.sum 1 (λ _ → ST.∣ β .fst ∣₂) (λ _ → b) ≡ B.scalar b
      choose false = refl
      choose true = E.rUnitₕ n ST.∣ β .fst ∣₂

  basis : C.PointedBasis
  C.PointedBasis.count basis = 1
  C.PointedBasis.β basis _ = β
  C.PointedBasis.equivalent basis = subst isEquiv (sym (funExt agrees))
    (isoToIsEquiv (compIso bits-one B.equivalence))
