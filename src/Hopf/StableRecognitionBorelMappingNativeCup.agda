{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingNativeCup where

-- The original Mapping smash cup at BOTH actual high degrees has the
-- ordinary cup value in the specified TOTAL coefficient coordinate.
-- The positive-right presentation is transported as a whole formula;
-- no cast is silently dropped from its source or its target.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Group.Base using (πGr)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionFiniteDecoderStep as Height
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionBorelMappingSmashCup as Native
import Hopf.StableRecognitionBorelMappingTotalDecoder as Total
import Hopf.StableRecognitionBorelMappingCoefficientTransport as Coefficient

module At (A : Type) (n j p q : ℕ) where
  private
    k = suc (suc n)
    l = suc (suc j)
    d = Mapping.height k j
    total = suc (suc d)
    t = p +' q
    M = Mapping.height k p
    N = Mapping.height l q
    m = Mapping.height (suc j) q
    right-degree : suc m ≡ N
    right-degree = sym (Height.height-suc (suc j) q)
    module T = Coefficient.At A
    module C = Mapping.At A
    module Old = Total.At A m n j p q right-degree
    module P (H : ℕ) = Native.At A M H

    native-product : (H : ℕ)
      → fst (πGr (suc n) (Mapping.Mapping A M))
      → fst (πGr (suc j) (Mapping.Mapping A H))
      → fst (πGr (suc d) (Mapping.Mapping A (M +' H)))
    native-product H = Integral.At.product (P.X H) (P.Y H) (P.Z H) (P.smash H) n j

    left : fst (πGr (suc n) (Mapping.Mapping A M)) → Cohomology.coHom p ℤ/2 A
    left = Iso.fun (C.coordinates k p)

    Statement : (H : ℕ) → H ≡ N → Type
    Statement H e = (target : M +' H ≡ Mapping.height total t)
      (x : fst (πGr (suc n) (Mapping.Mapping A M)))
      (y : fst (πGr (suc j) (Mapping.Mapping A H)))
      → T.value total t (M +' H) target (native-product H x y)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} (left x) (T.value l q H e y)

    at-positive : Statement (suc m) right-degree
    at-positive target x y =
      T.same-degree total t (M +' suc m) target Old.target-degree (native-product (suc m) x y)
        ∙ Old.product x y

    at-native : Statement N refl
    at-native = transport
      (λ i → Statement (right-degree i) (λ h → right-degree (i ∨ h))) at-positive

  target-degree : M +' N ≡ Mapping.height total t
  target-degree = cong (M +'_) (sym right-degree) ∙ Old.target-degree

  opaque
    product : (x : fst (πGr (suc n) (Mapping.Mapping A M)))
      (y : fst (πGr (suc j) (Mapping.Mapping A N)))
      → T.value total t (M +' N) target-degree (native-product N x y)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q}
          (Iso.fun (C.coordinates k p) x) (Iso.fun (C.coordinates l q) y)
    product x y = at-native target-degree x y
      ∙ cong (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} (left x)) (T.native l q y)
