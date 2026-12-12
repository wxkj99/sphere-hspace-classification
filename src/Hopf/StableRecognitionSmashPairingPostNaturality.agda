{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashPairingPostNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→; Ω^→∘∙)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; π'∘∙Hom; π'Gr≅πGr)
import Cubical.HITs.SetTruncation as ST
import Sphere.EMEval as Sphere
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionPointedMappingNaturality as Naturality
import Hopf.StableRecognitionSmashHomotopyPairing as Raw
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionPiLoopNaturality as Loop

module At (X Y Z Z' : Pointed₀) (μ : X ⋀∙ Y →∙ Z)
  (f : Z →∙ Z') (homogeneous : isHomogeneous Z') where
  private
    module P = Mapping.Smash X Y Z μ
    module Q = Mapping.Smash X Y Z' (f ∘∙ μ)

  opaque
    curried : Q.curried ≡ post∘∙ Y f ∘∙ P.curried
    curried = →∙Homogeneous≡ (isHomogeneous→∙ homogeneous)
      (funExt λ x → →∙Homogeneous≡ homogeneous refl)

    adjoint : (k : ℕ)
      → Q.adjoint k ≡ post∘∙ Y (Ω^→ k f) ∘∙ P.adjoint k
    adjoint k =
      cong (Mapping.transpose Y Z' k ∘∙_)
        (cong (Ω^→ k) curried ∙ Ω^→∘∙ k (post∘∙ Y f) P.curried)
      ∙ sym (∘∙-assoc (Mapping.transpose Y Z' k)
        (Ω^→ k (post∘∙ Y f)) (Ω^→ k P.curried))
      ∙ cong (_∘∙ Ω^→ k P.curried) (Naturality.transpose-post Y Z Z' f k)
      ∙ ∘∙-assoc (post∘∙ Y (Ω^→ k f)) (Mapping.transpose Y Z k)
        (Ω^→ k P.curried)

  module InDegree (n m : ℕ) where
    private
      module RP = Raw.At X Y Z μ n m
      module RQ = Raw.At X Y Z' (f ∘∙ μ) n m
      module IP = Integral.At X Y Z μ n m
      module IQ = Integral.At X Y Z' (f ∘∙ μ) n m

    opaque
      raw : (x : fst RP.First) (y : fst RP.Second)
        → RQ.product x y
          ≡ fst (π'∘∙Hom (suc m) (Ω^→ (suc (suc n)) f)) (RP.product x y)
      raw = ST.elim2 (λ _ _ → ST.isSetPathImplicit)
        (λ p g → cong ST.∣_∣₂
          (cong (λ h → fst h p ∘∙ g) (adjoint (suc (suc n)))
           ∙ ∘∙-assoc (Ω^→ (suc (suc n)) f)
               (fst (P.adjoint (suc (suc n))) p) g))

      target-coordinate : (x : fst RP.Target)
        → fst IQ.target-map
            (fst (π'∘∙Hom (suc m) (Ω^→ (suc (suc n)) f)) x)
          ≡ fst (πHom (suc IP.degree) f) (fst IP.target-map x)
      target-coordinate x =
        cong (Iso.fun (fst (Integral.loop-coordinate Z' (suc (suc n)) m)))
          (Sphere.π-sphere-natural (suc m) (Ω^→ (suc (suc n)) f) x)
        ∙ Loop.finite (suc (suc n)) m f
          (Iso.fun (fst (π'Gr≅πGr (suc m) ((Ω^ (suc (suc n))) Z))) x)

      product : (x : fst (Integral.π-module X n))
        (y : fst (Integral.π-module Y m))
        → IQ.product x y ≡ fst (πHom (suc IP.degree) f) (IP.product x y)
      product x y = cong (fst IQ.target-map) (raw x (fst IP.source-coordinate y))
        ∙ target-coordinate (RP.product x (fst IP.source-coordinate y))

module RelativeAt (X Y Z Z' : Pointed₀) (μ : X ⋀∙ Y →∙ Ω Z)
  (f : Z →∙ Z') (n m : ℕ) where
  private
    module P = Relative.At X Y Z μ n m
    module Q = Relative.At X Y Z' (Ω→ f ∘∙ μ) n m
    module N = At.InDegree X Y (Ω Z) (Ω Z') μ (Ω→ f)
      (isHomogeneousPath _ _) n m

  opaque
    product : (x : fst (Integral.π-module X n))
      (y : fst (Integral.π-module Y m))
      → Q.product x y ≡ fst (πHom (suc P.degree) f) (P.product x y)
    product x y = cong (fst Q.shift) (N.product x y)
      ∙ Loop.one (suc P.P.degree) f (P.P.product x y)
