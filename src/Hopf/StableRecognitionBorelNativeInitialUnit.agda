{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelNativeInitialUnit where

-- The entire actual product/unit predicate follows the good native
-- index paths.  The target uses literal physical addition, matching
-- the finite product family's exact product-coordinate record.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤; zero-≤; suc-≤-suc)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Module using (LeftModule)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedPairingCoordinates as Pair
import Hopf.StableRecognitionDerivedPositiveCoordinates as Positive
import Hopf.StableRecognitionDerivedInitialProduct as Initial
import Hopf.StableRecognitionOffsetFirstPageCoordinates as Ordinary
import Hopf.StableRecognitionBorelInitialProductUnit as Unit
import Hopf.StableRecognitionBorelInitialProductChoices as Choices

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B))
  (p q : ℕ) where
  private
    module U = Unit.At B F connected q
    module L = Ordinary.At B F connected 0 0
    module R = Ordinary.At B F connected p q

  ordinary-unit = U.ordinary-unit

  LeftIndex RightIndex : Type
  LeftIndex = Σ[ i ∈ L.Index ] (3 ≤ Coordinates.a (snd i))
  RightIndex = Σ[ j ∈ R.Index ] (3 ≤ Coordinates.a (snd j))

  left-module : LeftIndex → LeftModule Integral.ℤRing ℓ-zero
  left-module i = L.module-at (fst i)

  right-module : RightIndex → LeftModule Integral.ℤRing ℓ-zero
  right-module j = R.module-at (fst j)

  output : LeftIndex → RightIndex → R.Index
  output ((M , a) , large-a) ((N , b) , large-b) = M + N , Pair.product-coordinates a b

  product : (i : LeftIndex) (j : RightIndex)
    → Bilinear {R = Integral.ℤRing} (left-module i) (right-module j) (R.module-at (output i j))
  product ((M , a) , large-a) ((N , b) , large-b) = Initial.At.product (typ B) F M N
    (Coordinates.a a) (Coordinates.a b) (Coordinates.k a) (Coordinates.k b)
    (Positive.predecessor (Coordinates.a a) large-a)
    (Positive.predecessor (Coordinates.a b) large-b)
    (Positive.successor (Coordinates.a a) large-a)
    (Positive.successor (Coordinates.a b) large-b)

  left-ordinary : (i : LeftIndex) → fst (left-module i) → fst L.TargetGroup
  left-ordinary i = Iso.fun (fst (L.ordinary (fst i)))

  right-ordinary : (j : RightIndex) → fst (right-module j) → fst R.TargetGroup
  right-ordinary j = Iso.fun (fst (R.ordinary (fst j)))

  target-ordinary : (i : LeftIndex) (j : RightIndex)
    → fst (R.module-at (output i j)) → fst R.TargetGroup
  target-ordinary i j = Iso.fun (fst (R.ordinary (output i j)))

  Formula : LeftIndex → RightIndex → Type
  Formula i j = (x : fst (left-module i)) (y : fst (right-module j))
    → left-ordinary i x ≡ ordinary-unit
    → target-ordinary i j (Bilinear.value (product i j) x y) ≡ right-ordinary j y

  canonical-left : ℕ → LeftIndex
  canonical-left n = L.canonical n , suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))

  canonical-right : ℕ → RightIndex
  canonical-right j = R.canonical j , suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))

  private
    module Canonical (n j : ℕ) where
      private
        left = canonical-left n
        right = canonical-right j
        out = snd (output left right)
        module P0 = U.InDegree n j p
        module C = Choices.At (typ B) F (fst (fst left)) (fst (fst right))
          (Coordinates.a (snd (fst left))) (Coordinates.a (snd (fst right))) n j

      value : Formula left right
      value x y unit-coordinate =
        cong (λ μ → target-ordinary left right (Bilinear.value μ x y))
          (C.actual (snd left) (snd right) (2 + (n + 0)) (2 + (j + p)) refl refl)
        ∙ cong (λ e → Iso.fun (fst e) (Bilinear.value P0.product x y))
          (R.proof-independent (Coordinates.a out) (Coordinates.k out)
            (Coordinates.stage out) (Coordinates.stage P0.output)
            (Coordinates.degree out) (Coordinates.degree P0.output))
        ∙ P0.formula x y
          (sym (cong (λ e → Iso.fun (fst e) x) (L.canonical-coordinate n)) ∙ unit-coordinate)
        ∙ sym (cong (λ e → Iso.fun (fst e) y) (R.canonical-coordinate j))

    left-path : (i : LeftIndex) → canonical-left (Coordinates.k (snd (fst i))) ≡ i
    left-path i = Σ≡Prop (λ _ → isProp≤) (L.canonical-path (fst i))

    right-path : (j : RightIndex) → canonical-right (Coordinates.k (snd (fst j))) ≡ j
    right-path j = Σ≡Prop (λ _ → isProp≤) (R.canonical-path (fst j))

  opaque
    formula : (i : LeftIndex) (j : RightIndex) → Formula i j
    formula i j = subst2 Formula (left-path i) (right-path j)
      (Canonical.value (Coordinates.k (snd (fst i))) (Coordinates.k (snd (fst j))))
