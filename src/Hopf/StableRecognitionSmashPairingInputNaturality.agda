{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashPairingInputNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω^→; Ω^→∘∙)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; π'∘∙Hom; π'Gr≅πGr)
import Cubical.HITs.SetTruncation as ST
import Sphere.EMEval as Sphere
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionPointedMappingPreNaturality as Pre
import Hopf.StableRecognitionSmashHomotopyPairing as Raw
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative

module First (X X' Y Z : Pointed₀) (f : X →∙ X')
  (μ : X' ⋀∙ Y →∙ Z) (homogeneous : isHomogeneous Z) where
  private
    ν = μ ∘∙ (f ⋀→∙ idfun∙ Y)
    module P = Mapping.Smash X Y Z ν
    module Q = Mapping.Smash X' Y Z μ

  opaque
    curried : P.curried ≡ Q.curried ∘∙ f
    curried = →∙Homogeneous≡ (isHomogeneous→∙ homogeneous)
      (funExt λ x → →∙Homogeneous≡ homogeneous refl)

    adjoint : (k : ℕ) → P.adjoint k ≡ Q.adjoint k ∘∙ Ω^→ k f
    adjoint k = cong (Mapping.transpose Y Z k ∘∙_)
      (cong (Ω^→ k) curried ∙ Ω^→∘∙ k Q.curried f)
      ∙ sym (∘∙-assoc (Mapping.transpose Y Z k) (Ω^→ k Q.curried) (Ω^→ k f))

  module InDegree (n m : ℕ) where
    private
      module RP = Raw.At X Y Z ν n m
      module RQ = Raw.At X' Y Z μ n m
      module IP = Integral.At X Y Z ν n m
      module IQ = Integral.At X' Y Z μ n m

    opaque
      raw : (x : fst RP.First) (y : fst RP.Second)
        → RP.product x y ≡ RQ.product (fst (πHom (suc n) f) x) y
      raw = ST.elim2 (λ _ _ → ST.isSetPathImplicit)
        (λ p g → cong ST.∣_∣₂
          (cong (λ h → fst h p ∘∙ g) (adjoint (suc (suc n)))))

      product : (x : fst (Integral.π-module X n))
        (y : fst (Integral.π-module Y m))
        → IP.product x y ≡ IQ.product (fst (πHom (suc n) f) x) y
      product x y = cong (fst IP.target-map) (raw x (fst IP.source-coordinate y))

module Second (X Y Y' Z : Pointed₀) (f : Y →∙ Y')
  (μ : X ⋀∙ Y' →∙ Z) (homogeneous : isHomogeneous Z) where
  private
    ν = μ ∘∙ (idfun∙ X ⋀→∙ f)
    module P = Mapping.Smash X Y Z ν
    module Q = Mapping.Smash X Y' Z μ

  opaque
    curried : P.curried ≡ Pre.pre f Z ∘∙ Q.curried
    curried = →∙Homogeneous≡ (isHomogeneous→∙ homogeneous)
      (funExt λ x → →∙Homogeneous≡ homogeneous refl)

    adjoint : (k : ℕ)
      → P.adjoint k ≡ Pre.pre f ((Ω^ k) Z) ∘∙ Q.adjoint k
    adjoint k =
      cong (Mapping.transpose Y Z k ∘∙_)
        (cong (Ω^→ k) curried ∙ Ω^→∘∙ k (Pre.pre f Z) Q.curried)
      ∙ sym (∘∙-assoc (Mapping.transpose Y Z k)
        (Ω^→ k (Pre.pre f Z)) (Ω^→ k Q.curried))
      ∙ cong (_∘∙ Ω^→ k Q.curried) (Pre.transpose-pre Y' Y Z f k)
      ∙ ∘∙-assoc (Pre.pre f ((Ω^ k) Z)) (Mapping.transpose Y' Z k)
        (Ω^→ k Q.curried)

  module InDegree (n m : ℕ) where
    private
      module RP = Raw.At X Y Z ν n m
      module RQ = Raw.At X Y' Z μ n m
      module IP = Integral.At X Y Z ν n m
      module IQ = Integral.At X Y' Z μ n m

    opaque
      raw : (x : fst RP.First) (y : fst RP.Second)
        → RP.product x y ≡ RQ.product x (fst (π'∘∙Hom (suc m) f) y)
      raw = ST.elim2 (λ _ _ → ST.isSetPathImplicit)
        (λ p g → cong ST.∣_∣₂
          (cong (λ h → fst h p ∘∙ g) (adjoint (suc (suc n)))
           ∙ ∘∙-assoc (fst (Q.adjoint (suc (suc n))) p) f g))

      source-coordinate : (y : fst (πGr (suc m) Y))
        → fst (π'∘∙Hom (suc m) f) (fst IP.source-coordinate y)
          ≡ fst IQ.source-coordinate (fst (πHom (suc m) f) y)
      source-coordinate y = isoFunInjective (fst (π'Gr≅πGr (suc m) Y')) _ _
        (Sphere.π-sphere-natural (suc m) f (fst IP.source-coordinate y)
         ∙ cong (fst (πHom (suc m) f)) (Iso.sec (fst (π'Gr≅πGr (suc m) Y)) y)
         ∙ sym (Iso.sec (fst (π'Gr≅πGr (suc m) Y')) (fst (πHom (suc m) f) y)))

      product : (x : fst (Integral.π-module X n))
        (y : fst (Integral.π-module Y m))
        → IP.product x y ≡ IQ.product x (fst (πHom (suc m) f) y)
      product x y = cong (fst IP.target-map)
        (raw x (fst IP.source-coordinate y)
         ∙ cong (RQ.product x) (source-coordinate y))

module RelativeFirst (X X' Y Z : Pointed₀) (f : X →∙ X')
  (μ : X' ⋀∙ Y →∙ Ω Z) (n m : ℕ) where
  private
    module P = Relative.At X Y Z (μ ∘∙ (f ⋀→∙ idfun∙ Y)) n m
    module Q = Relative.At X' Y Z μ n m
    module N = First.InDegree X X' Y (Ω Z) f μ (isHomogeneousPath _ _) n m

  product : (x : fst (Integral.π-module X n)) (y : fst (Integral.π-module Y m))
    → P.product x y ≡ Q.product (fst (πHom (suc n) f) x) y
  product x y = cong (fst P.shift) (N.product x y)

module RelativeSecond (X Y Y' Z : Pointed₀) (f : Y →∙ Y')
  (μ : X ⋀∙ Y' →∙ Ω Z) (n m : ℕ) where
  private
    module P = Relative.At X Y Z (μ ∘∙ (idfun∙ X ⋀→∙ f)) n m
    module Q = Relative.At X Y' Z μ n m
    module N = Second.InDegree X Y Y' (Ω Z) f μ (isHomogeneousPath _ _) n m

  product : (x : fst (Integral.π-module X n)) (y : fst (Integral.π-module Y m))
    → P.product x y ≡ Q.product x (fst (πHom (suc m) f) y)
  product x y = cong (fst P.shift) (N.product x y)
