{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelFiniteInitialPure where

-- The ACTUAL fixed-offset finite page multiplication has the ordinary
-- pure insertion formula.  Its native P0 product and its global
-- 2M-to-M inverse are exactly those of FinitePageProducts; there is no
-- supplied product family or separate multiplicativity assumption.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionDerivedIndices using (offset; guard)
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedNativeRange as Range
import Hopf.StableRecognitionWhiteheadOffsetPhysicalPages as Physical
import Hopf.StableRecognitionFinitePageProducts as Products
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionOffsetFirstPageSelected as Fold
import Hopf.StableRecognitionBorelNativeInitialSum as Native
import Hopf.StableRecognitionBorelPureInsertionCalculus as Insertion

private
  shuffle-total : (p q r u : ℕ) → (p + q) + (r + u) ≡ (p + r) + (q + u)
  shuffle-total p q r u = solveℕ!

  left-total : (p q r u : ℕ) → p + q ≤ (p + r) + (q + u)
  left-total p q r u = subst (p + q ≤_) (shuffle-total p q r u) ≤SumLeft

  right-total : (p q r u : ℕ) → r + u ≤ (p + r) + (q + u)
  right-total p q r u = subst (r + u ≤_) (shuffle-total p q r u) ≤SumRight

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B))
  (D p q s r : ℕ) (total : (p + s) + (q + r) ≤ guard D) where
  left-bound : p + q ≤ guard D
  left-bound = ≤-trans (left-total p q s r) total

  right-bound : s + r ≤ guard D
  right-bound = ≤-trans (right-total p q s r) total

  private
    M = offset D
    module P = Products.At (typ B) F D 0 zero-≤
    module H = Physical.Sections (typ B) F
    module X = First.At B F connected D p q left-bound
    module Y = First.At B F connected D s r right-bound
    module Z = First.At B F connected D (p + s) (q + r) total
    module LX = Fold.At B F connected D p q left-bound
    module RY = Fold.At B F connected D s r right-bound
    module TZ = Fold.At B F connected D (p + s) (q + r) total
    module I = Insertion.On (typ B) (F (pt B))
    left = Coordinates.selected D 0 p q zero-≤ left-bound
    right = Coordinates.selected D 0 s r zero-≤ right-bound
    left-large = Range.finite-native D 0 p q left zero-≤ left-bound
    right-large = Range.finite-native D 0 s r right zero-≤ right-bound

  product = P.products p q s r total
  left-ordinary = X.ordinary
  right-ordinary = Y.ordinary
  target-ordinary = Z.ordinary

  opaque
    formula : (c : Cohomology.coHom q ℤ/2 (F (pt B)))
      (d : Cohomology.coHom r ℤ/2 (F (pt B)))
      (x : fst (H.page M 0 p q)) (y : fst (H.page M 0 s r))
      (u : Cohomology.coHom p ℤ/2 (typ B)) (v : Cohomology.coHom s ℤ/2 (typ B))
      → Iso.fun (fst left-ordinary) x ≡ I.insert p q c u
      → Iso.fun (fst right-ordinary) y ≡ I.insert s r d v
      → Iso.fun (fst target-ordinary) (Bilinear.value product x y)
        ≡ I.insert (p + s) (q + r) (I.fiber-cup q r c d) (I.base-cup p s u v)
    formula c d x y u v left-pure right-pure =
      TZ.fold-native M (snd (N.output il ir))
        (Bilinear.value (N.product il ir)
          (fst (LinearIso.forward (H.coordinate left)) x)
          (fst (LinearIso.forward (H.coordinate right)) y))
      ∙ N.formula il ir
          (fst (LinearIso.forward (H.coordinate left)) x)
          (fst (LinearIso.forward (H.coordinate right)) y) u v
          (LX.selected-coordinate x ∙ left-pure)
          (RY.selected-coordinate y ∙ right-pure)
      where
      module N = Native.At.InDegree B F connected q r c d p s
      il : N.LeftIndex
      il = (M , left) , left-large
      ir : N.RightIndex
      ir = (M , right) , right-large
