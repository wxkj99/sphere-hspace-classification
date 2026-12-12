{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSmashProductTransfer where

-- Transfer lowest-product faithfulness through SPECIFIED pointed EM
-- coordinates. All products remain the implemented integral products,
-- and their input/output naturality is proved for these very maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionSmashPairingInputNaturality as Input
import Hopf.StableRecognitionSmashPairingPostNaturality as Output
import Hopf.StableRecognitionBorelSmashProductFaithfulness as Faithfulness

module At (C D E : AbGroup ℓ-zero) (n j : ℕ) (X Y Z : Pointed₀)
  (left-coordinate : EM∙ C (suc (suc n)) ≃∙ X)
  (right-coordinate : EM∙ D (suc (suc j)) ≃∙ Y)
  (target-coordinate : Z ≃∙ Faithfulness.At.Z C D E n j) where
  private
    module F = Faithfulness.At C D E n j
    left-map = ≃∙map left-coordinate
    right-map = ≃∙map right-coordinate
    target-map = ≃∙map target-coordinate
    homogeneous = isHomogeneousEM {G = E} (suc (suc F.degree))
    module P (μ : X ⋀∙ Y →∙ Z) = Pairing.At X Y Z μ n j

  post : (X ⋀∙ Y →∙ Z) → X ⋀∙ Y →∙ F.Z
  post μ = target-map ∘∙ μ

  first : (X ⋀∙ Y →∙ Z) → F.X ⋀∙ Y →∙ F.Z
  first μ = post μ ∘∙ (left-map ⋀→∙ id∙ Y)

  conjugate : (X ⋀∙ Y →∙ Z) → F.Domain →∙ F.Z
  conjugate μ = first μ ∘∙ (id∙ F.X ⋀→∙ right-map)

  private
    module Q (μ : X ⋀∙ Y →∙ Z) = Pairing.At F.X F.Y F.Z (conjugate μ) n j
    module First (μ : X ⋀∙ Y →∙ Z) = Input.First.InDegree F.X X Y F.Z
      left-map (post μ) homogeneous n j
    module Second (μ : X ⋀∙ Y →∙ Z) = Input.Second.InDegree F.X F.Y Y F.Z
      right-map (first μ) homogeneous n j
    module Post (μ : X ⋀∙ Y →∙ Z) = Output.At.InDegree X Y Z F.Z
      μ target-map homogeneous n j

  opaque
    conjugate-product : (μ : X ⋀∙ Y →∙ Z)
      (x : fst (πGr (suc n) F.X)) (y : fst (πGr (suc j) F.Y))
      → Q.product μ x y
        ≡ fst (πHom (suc F.degree) target-map)
          (P.product μ (fst (πHom (suc n) left-map) x)
            (fst (πHom (suc j) right-map) y))
    conjugate-product μ x y = Second.product μ x y
      ∙ First.product μ x (fst (πHom (suc j) right-map) y)
      ∙ Post.product μ (fst (πHom (suc n) left-map) x)
          (fst (πHom (suc j) right-map) y)

  SameProduct : (μ ν : X ⋀∙ Y →∙ Z) → Type
  SameProduct μ ν = (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
    → P.product μ x y ≡ P.product ν x y

  module Compare (μ ν : X ⋀∙ Y →∙ Z) (same : SameProduct μ ν) where
    private
      same-conjugate : F.SameProduct (conjugate μ) (conjugate ν)
      same-conjugate x y = conjugate-product μ x y
        ∙ cong (fst (πHom (suc F.degree) target-map))
          (same (fst (πHom (suc n) left-map) x) (fst (πHom (suc j) right-map) y))
        ∙ sym (conjugate-product ν x y)

      conjugate-equality : conjugate μ ≡ conjugate ν
      conjugate-equality = F.Compare.faithful (conjugate μ) (conjugate ν) same-conjugate

      at-generators : (x : typ X) (y : typ Y)
        → fst (post μ) (inr (x , y)) ≡ fst (post ν) (inr (x , y))
      at-generators x y =
        cong (λ z → fst (post μ) (inr z))
          (sym (λ i → secEq (fst left-coordinate) x i , secEq (fst right-coordinate) y i))
        ∙ cong (λ h → fst h (inr (invEq (fst left-coordinate) x , invEq (fst right-coordinate) y)))
          conjugate-equality
        ∙ cong (λ z → fst (post ν) (inr z))
          (λ i → secEq (fst left-coordinate) x i , secEq (fst right-coordinate) y i)

      post-equality : post μ ≡ post ν
      post-equality = ⋀→∙Homogeneous≡ homogeneous at-generators

    opaque
      faithful : μ ≡ ν
      faithful = isoFunInjective (pre∘∙equiv target-coordinate) μ ν post-equality
