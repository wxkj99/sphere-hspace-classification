{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFinitePageWindowPairing where

-- The actual finite products, their seven window entries, their three
-- signed laws, and their H = next formula all use the SAME 2M -> M
-- inverse grid map.  The underlying selected finite windows are the
-- original DerivedFinitePages windows.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedNativeRange as Range
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionFinitePageProducts as Products
import Hopf.StableRecognitionFinitePageProductCoordinates as Same
import Hopf.StableRecognitionActualPhysicalWindowPairing as Physical
import Hopf.StableRecognitionOffsetCoordinates as Shift
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionOffsetWindowChoice as Choice
import Hopf.StableRecognitionSignedPairingPostcompose as Post
import Hopf.StableRecognitionFixedOffsetPairing as Fixed
import Hopf.StableRecognitionWhiteheadOffsetAdditiveInverseGrid as Inverse

module At (B : Type) (F : B → Type) (D s : ℕ) (pages : suc s ≤ guard D)
  (p q r u : ℕ) (total : (p + r) + (q + u) ≤ guard D) where
  private
    M = offset D
    left-bound = ≤-trans (Same.left-total p q r u) total
    right-bound = ≤-trans (Same.right-total p q r u) total
    left = Coordinates.selected D (suc s) p q pages left-bound
    right = Coordinates.selected D (suc s) r u pages right-bound
    output = Coordinates.selected D (suc s) (p + r) (q + u) pages total
    left-large = Range.finite-native D (suc s) p q left pages left-bound
    right-large = Range.finite-native D (suc s) r u right pages right-bound
    module A = Physical.At B F M M s p q r u left right left-large right-large
    module P = Finite.At B F D
    module W = P.Step s p q pages left-bound
    module V = P.Step s r u pages right-bound
    module T = P.Step s (p + r) (q + u) pages total
    module High = Grid.At.Step B F (M + M) s (p + r) (q + u) (Shift.shift M output)
    module Changed = Choice.At B F (M + M) s (p + r) (q + u) A.target (Shift.shift M output)
    module Postponed = Post.At A.pairing Changed.map
    module Before = FromSigned A.pairing
    module After = FromSigned Postponed.pairing
    module Fold = Fixed.At.Given B F M s (p + r) (q + u) output Postponed.pairing
    module I = Inverse.At B F M M
    module Current = Products.At B F D s (<-weaken pages)
    module Next = Products.At B F D (suc s) pages

    raw-next-formula : ∀ x y
      → fst (LinearIso.forward High.next-page-coordinates) (Bilinear.value After.homology-product x y)
        ≡ Bilinear.value A.next-product x y
    raw-next-formula x y = cong (fst (LinearIso.forward High.next-page-coordinates))
        (sym (Postponed.homology-square x y))
      ∙ Changed.next-value (Bilinear.value Before.homology-product x y)
      ∙ A.homology-is-next x y

    module NextFold = Fold.WithNext A.next-product raw-next-formula
    module CurrentSame = Same.At B F D s (<-weaken pages) p q r u total
      (Coordinates.center left) (Coordinates.center right)
      (Range.shift-preserves (suc s) (Coordinates.a left) left-large)
      (Range.shift-preserves (suc s) (Coordinates.a right) right-large)
    module NextSame = Same.At B F D (suc s) pages p q r u total left right left-large right-large

  pairing : SignedPairing W.Concrete.actual-window V.Concrete.actual-window T.Concrete.actual-window
  pairing = Fold.pairing

  center-value : ∀ x y → Bilinear.value (SignedPairing.center-center pairing) x y
    ≡ Bilinear.value (Current.products p q r u total) x y
  center-value x y = Fold.center-value x y
    ∙ cong (fst (I.map s (p + r) (q + u)))
      (Changed.center-value (Bilinear.value (SignedPairing.center-center A.pairing) x y)
        ∙ A.center-value x y)
    ∙ CurrentSame.value x y

  private
    module H = FromSigned pairing

  homology-is-next : (x : Homology.H W.Concrete.actual-window) (y : Homology.H V.Concrete.actual-window)
    → fst (LinearIso.forward T.next-page-coordinates) (Bilinear.value H.homology-product x y)
      ≡ Bilinear.value (Next.products p q r u total)
        (fst (LinearIso.forward W.next-page-coordinates) x)
        (fst (LinearIso.forward V.next-page-coordinates) y)
  homology-is-next x y = NextFold.homology-is-next x y
    ∙ NextSame.value (fst (LinearIso.forward W.next-page-coordinates) x)
      (fst (LinearIso.forward V.next-page-coordinates) y)
