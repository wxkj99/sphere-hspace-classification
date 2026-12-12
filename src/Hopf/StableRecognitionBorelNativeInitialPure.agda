{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelNativeInitialPure where

-- The actual P0 product at ANY valid native indices.  The complete
-- predicate, including the original product, its chosen predecessor,
-- all three ordinary decoders, and both elements, follows the index
-- paths.  This is the initial member of the all-pages product family.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤; zero-≤; suc-≤-suc)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Module using (LeftModule)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionDerivedPairingCoordinates as Pair
import Hopf.StableRecognitionDerivedPositiveCoordinates as Positive
import Hopf.StableRecognitionDerivedInitialProduct as Initial
import Hopf.StableRecognitionOffsetFirstPageCoordinates as Ordinary
import Hopf.StableRecognitionBorelInitialProductPure as Pure
import Hopf.StableRecognitionBorelInitialProductChoices as Choices

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B))
  (q r : ℕ) (c : Cohomology.coHom q ℤ/2 (F (pt B)))
  (d : Cohomology.coHom r ℤ/2 (F (pt B))) where
  private module P = Pure.At B F connected q r c d

  insert-left = P.insert-left
  insert-right = P.insert-right
  insert-target = P.insert-target

  module InDegree (p s : ℕ) where
    private
      module L = Ordinary.At B F connected p q
      module R = Ordinary.At B F connected s r
      module T = Ordinary.At B F connected (p +' s) (q +' r)

    LeftIndex RightIndex : Type
    LeftIndex = Σ[ i ∈ L.Index ] (3 ≤ Coordinates.a (snd i))
    RightIndex = Σ[ i ∈ R.Index ] (3 ≤ Coordinates.a (snd i))

    left-module : LeftIndex → LeftModule Integral.ℤRing ℓ-zero
    left-module i = L.module-at (fst i)

    right-module : RightIndex → LeftModule Integral.ℤRing ℓ-zero
    right-module i = R.module-at (fst i)

    output : LeftIndex → RightIndex → T.Index
    output ((M , a) , large-a) ((N , b) , large-b) .fst = M + N
    output ((M , a) , large-a) ((N , b) , large-b) .snd .Coordinates.a =
      Coordinates.a a + Coordinates.a b + zero
    output ((M , a) , large-a) ((N , b) , large-b) .snd .Coordinates.k =
      Coordinates.k a + Coordinates.k b + zero + 3
    output ((M , a) , large-a) ((N , b) , large-b) .snd .Coordinates.stage =
      cong (((Coordinates.a a + Coordinates.a b + zero) + zero) +_) (+'≡+ q r)
      ∙ Coordinates.stage (Pair.product-coordinates a b)
    output ((M , a) , large-a) ((N , b) , large-b) .snd .Coordinates.degree =
      cong ((Coordinates.k a + Coordinates.k b + zero + 3 + zero) +_)
        (cong (_+ 3) (cong₂ _+_ (+'≡+ p s) (+'≡+ q r)))
      ∙ Coordinates.degree (Pair.product-coordinates a b)

    product : (i : LeftIndex) (j : RightIndex)
      → Bilinear {R = Integral.ℤRing} (left-module i) (right-module j) (T.module-at (output i j))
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
      → fst (T.module-at (output i j)) → fst T.TargetGroup
    target-ordinary i j = Iso.fun (fst (T.ordinary (output i j)))

    Formula : LeftIndex → RightIndex → Type
    Formula i j = (x : fst (left-module i)) (y : fst (right-module j))
      (u : Cohomology.coHom p ℤ/2 (typ B)) (v : Cohomology.coHom s ℤ/2 (typ B))
      → left-ordinary i x ≡ insert-left p u
      → right-ordinary j y ≡ insert-right s v
      → target-ordinary i j (Bilinear.value (product i j) x y)
        ≡ insert-target (p +' s) (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} u v)

    canonical-left : ℕ → LeftIndex
    canonical-left n = L.canonical n , suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))

    canonical-right : ℕ → RightIndex
    canonical-right j = R.canonical j , suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))

    private
      module Canonical (n j : ℕ) where
        private
          left = canonical-left n
          right = canonical-right j
          module P0 = P.InDegree n j p s
          module C = Choices.At (typ B) F (fst (fst left)) (fst (fst right))
            (Coordinates.a (snd (fst left))) (Coordinates.a (snd (fst right))) n j

        value : Formula left right
        value x y u v x-pure y-pure =
          cong (λ μ → target-ordinary left right (Bilinear.value μ x y))
            (C.actual (snd left) (snd right) (2 + (n + p)) (2 + (j + s)) refl refl)
          ∙ P0.formula x y u v
            (sym (cong (λ e → Iso.fun (fst e) x) (L.canonical-coordinate n)) ∙ x-pure)
            (sym (cong (λ e → Iso.fun (fst e) y) (R.canonical-coordinate j)) ∙ y-pure)

      left-path : (i : LeftIndex) → canonical-left (Coordinates.k (snd (fst i))) ≡ i
      left-path i = Σ≡Prop (λ _ → isProp≤) (L.canonical-path (fst i))

      right-path : (i : RightIndex) → canonical-right (Coordinates.k (snd (fst i))) ≡ i
      right-path i = Σ≡Prop (λ _ → isProp≤) (R.canonical-path (fst i))

    opaque
      formula : (i : LeftIndex) (j : RightIndex) → Formula i j
      formula i j = subst2 Formula (left-path i) (right-path j)
        (Canonical.value (Coordinates.k (snd (fst i))) (Coordinates.k (snd (fst j))))
