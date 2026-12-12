{-# OPTIONS --safe #-}
module Hopf.StableRecognitionFiniteComparisonNaturality where

-- Build the kernel coordinate square required by reverse comparison
-- from actual chain maps. The degree-zero coordinate only needs to be
-- injective: at the bottom it is the inclusion of cycles into the ambient
-- page. No kernel surjectivity is assumed in this constructor.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Embedding
open import Cubical.Functions.Surjection
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.TwoTermModule
open import Bott.Algebra.TwoTermNativeHomology
open import Bott.Algebra.TwoTermChainComparison
open import Hopf.StableRecognitionFiniteComparison
open import Hopf.StableRecognitionFiniteComparisonReverse using (MapCoordinates)

module KernelCoordinate {ℓ : Level} {R : Ring ℓ} {C D : TwoTerm R}
  (f : ChainMap C D) where
  module F = Induced f

  equivalence : isEquiv (fst (ChainMap.map₁ f))
    → Injective (fst (ChainMap.map₀ f)) → isEquiv (fst F.H₁-map)
  equivalence source-equiv target-mono = isEmbedding×isSurjection→isEquiv
    (injEmbedding F.HD.H₁-set
      (TwoTermComparison.kernel-injective f (equiv-injective source-equiv) _ _)
      , TwoTermComparison.kernel-surjective f
          (isEquiv→isSurjection source-equiv) target-mono)

module KernelSquare {ℓ : Level} {R : Ring ℓ}
  {C D A B : TwoTerm R}
  (f : ChainMap C D) (g : ChainMap A B)
  (u : ChainMap C A) (v : ChainMap D B)
  (u-source : isEquiv (fst (ChainMap.map₁ u)))
  (v-source : isEquiv (fst (ChainMap.map₁ v)))
  (u-target : Injective (fst (ChainMap.map₀ u)))
  (v-target : Injective (fst (ChainMap.map₀ v)))
  (source-square : ∀ x
    → fst (ChainMap.map₁ g) (fst (ChainMap.map₁ u) x)
      ≡ fst (ChainMap.map₁ v) (fst (ChainMap.map₁ f) x)) where

  module F = Induced f
  module G = Induced g
  module U = Induced u
  module V = Induced v

  coordinates : MapCoordinates (fst F.H₁-map) (fst G.H₁-map)
  coordinates .MapCoordinates.left = fst U.H₁-map ,
    KernelCoordinate.equivalence u u-source u-target
  coordinates .MapCoordinates.right = fst V.H₁-map ,
    KernelCoordinate.equivalence v v-source v-target
  coordinates .MapCoordinates.square x = G.HD.cycle-path (source-square (fst x))

  -- The coordinates are the specified chain maps restricted to actual
  -- cycles. These formulas keep the gluing usable on concrete page classes.
  left-value : (x : F.HC.H₁)
    → fst (fst (MapCoordinates.left coordinates) x) ≡ fst (ChainMap.map₁ u) (fst x)
  left-value x = refl

  right-value : (x : F.HD.H₁)
    → fst (fst (MapCoordinates.right coordinates) x) ≡ fst (ChainMap.map₁ v) (fst x)
  right-value x = refl

module Inclusion {ℓ : Level} {R : Ring ℓ} (C : TwoTerm R) where
  module H = NativeHomology C

  cycle-inclusion-injective : Injective (fst H.cycle-inclusion)
  cycle-inclusion-injective x y p = H.cycle-path p
