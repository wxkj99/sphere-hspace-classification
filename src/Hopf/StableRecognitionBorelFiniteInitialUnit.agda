{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelFiniteInitialUnit where

-- The SAME finite fixed-offset multiplication has a full initial left
-- unit law.  The specified 2M-to-M inverse, not a new equivalence, is
-- consumed through its proved ordinary-coordinate formula.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionDerivedIndices using (offset; guard)
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
import Hopf.StableRecognitionDerivedNativeRange as Range
import Hopf.StableRecognitionWhiteheadOffsetPhysicalPages as Physical
import Hopf.StableRecognitionFinitePageProducts as Products
import Hopf.StableRecognitionFinitePageProductCoordinates as Same
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionOffsetFirstPageSelected as Fold
import Hopf.StableRecognitionBorelNativeInitialUnit as Native

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B))
  (D p q : ℕ) (total : p + q ≤ guard D) where
  private
    M = offset D
    module P = Products.At (typ B) F D 0 zero-≤
    module H = Physical.Sections (typ B) F
    module X = First.At B F connected D 0 0 zero-≤
    module Y = First.At B F connected D p q total
    module LX = Fold.At B F connected D 0 0 zero-≤
    module RY = Fold.At B F connected D p q total
    module N = Native.At B F connected p q
    left = X.position
    right = Y.position
    left-large = Range.finite-native D 0 0 0 left zero-≤ zero-≤
    right-large = Range.finite-native D 0 p q right zero-≤ total
    il : N.LeftIndex
    il = (M , left) , left-large
    ir : N.RightIndex
    ir = (M , right) , right-large
    module S = Same.At (typ B) F D 0 zero-≤ 0 0 p q total left right left-large right-large

  product = P.products 0 0 p q total
  left-ordinary = X.ordinary
  right-ordinary = Y.ordinary
  ordinary-unit = N.ordinary-unit

  opaque
    formula : (x : fst (H.page M 0 0 0)) (y : fst (H.page M 0 p q))
      → Iso.fun (fst left-ordinary) x ≡ ordinary-unit
      → Bilinear.value product x y ≡ y
    formula x y unit-coordinate = isoFunInjective (fst right-ordinary) _ _
      (cong (Iso.fun (fst right-ordinary)) (sym (S.value x y))
       ∙ RY.fold-native M (snd (N.output il ir))
          (Bilinear.value (N.product il ir)
            (fst (LinearIso.forward (H.coordinate left)) x)
            (fst (LinearIso.forward (H.coordinate right)) y))
       ∙ N.formula il ir
          (fst (LinearIso.forward (H.coordinate left)) x)
          (fst (LinearIso.forward (H.coordinate right)) y)
          (LX.selected-coordinate x ∙ unit-coordinate)
       ∙ RY.selected-coordinate y)
