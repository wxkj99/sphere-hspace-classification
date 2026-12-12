{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFinitePageDifferentialProducts where

-- The original finite products satisfy unsigned Leibniz in their
-- actual E terms.  Integral D signs were retained upstream; only the
-- proved exponent-two E lower module removes the remaining sign here.
-- The two mixed entries accept arbitrary proved outgoing coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedExponentTwo using (ExponentTwo; sign-trivial)
open import Hopf.StableRecognitionDerivedIndices using (guard; offset)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedTowerExponentTwo as Characteristic
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionFinitePageProducts as Products
import Hopf.StableRecognitionFinitePageWindowPairingBounds as Pairing
import Hopf.StableRecognitionFinitePageWindowLowerProductsBounds as Lower
import Hopf.StableRecognitionGridOutgoingBilinearCoordinates as Shift
import Hopf.StableRecognitionGridOutgoingInto as Into
import Hopf.StableRecognitionGridPositiveCoordinates as Positive
import Hopf.StableRecognitionGridExponentTwo as GridTwo

module At (B : Type) (F : B → Type) (D k : ℕ) (pages : suc k ≤ guard D)
  (p q r u : ℕ) (total : (p + r) + (q + u) ≤ guard D)
  (left-total : p + q ≤ guard D) (right-total : r + u ≤ guard D) where
  private
    module P = Finite.At B F D
    module Current = Products.At B F D k (<-weaken pages)
    module W = P.Step k p q pages left-total
    module V = P.Step k r u pages right-total
    module T = P.Step k (p + r) (q + u) pages total
    module Pair = Pairing.At B F D k pages p q r u total left-total right-total
    module L = Lower.At B F D k pages p q r u total left-total right-total
    module C = Shift.Over.At Integral.ℤRing k (guard D) (P.page k) Current.products p q r u
    module O = Into.Over Integral.ℤRing
    module Pos = Positive.Over Integral.ℤRing
    module Two = GridTwo.Over Integral.ℤRing

  lc : Bilinear (Window.lower W.Concrete.actual-window) (P.page k r u) (Window.lower T.Concrete.actual-window)
  lc = SignedPairing.lower-center Pair.pairing
  cl : Bilinear (P.page k p q) (Window.lower V.Concrete.actual-window) (Window.lower T.Concrete.actual-window)
  cl = SignedPairing.center-lower Pair.pairing

  private
    page-two : (p q : ℕ) → ExponentTwo (P.page k p q)
    page-two p q = Characteristic.Sections.all-pages B F (offset D) k
      (Coordinates.stage-index D k p q) (Coordinates.loop-index D k p q)

    left-standard : (b : ℕ) (row : b + suc k ≡ q)
      (bound : ((p + suc (suc k)) + r) + (b + u) ≤ guard D)
      (x : fst (P.page k (p + suc (suc k)) b)) (y : fst (P.page k r u))
      → Bilinear.value lc (fst (LinearIso.backward (Pos.outgoing k (P.page k) p q (b , row))) x) y
        ≡ fst (O.into k (P.page k) (p + r) (q + u) ((p + suc (suc k)) + r) (b + u)
            C.left-column (C.left-row b row))
          (Bilinear.value (Current.products (p + suc (suc k)) b r u bound) x y)
    left-standard b row bound x y =
      cong (λ z → Bilinear.value lc z y) (sym (Actual.input-positive x))
      ∙ Actual.value x y
      ∙ cong₂ (λ column target-row → fst (O.into k (P.page k) (p + r) (q + u)
            ((p + suc (suc k)) + r) (b + u) column target-row)
          (Bilinear.value (Current.products (p + suc (suc k)) b r u bound) x y))
        (isSetℕ _ _ Actual.column C.left-column) (isSetℕ _ _ Actual.target-row (C.left-row b row))
      where
      module Actual = L.Left b row bound

    right-standard : (b : ℕ) (row : b + suc k ≡ u)
      (bound : (p + (r + suc (suc k))) + (q + b) ≤ guard D)
      (x : fst (P.page k p q)) (y : fst (P.page k (r + suc (suc k)) b))
      → Bilinear.value cl x (fst (LinearIso.backward (Pos.outgoing k (P.page k) r u (b , row))) y)
        ≡ fst (O.into k (P.page k) (p + r) (q + u) (p + (r + suc (suc k))) (q + b)
            C.right-column (C.right-row b row))
          (Bilinear.value (Current.products p q (r + suc (suc k)) b bound) x y)
    right-standard b row bound x y =
      cong (Bilinear.value cl x) (sym (Actual.input-positive y))
      ∙ Actual.value x y
      ∙ cong₂ (λ column target-row → fst (O.into k (P.page k) (p + r) (q + u)
            (p + (r + suc (suc k))) (q + b) column target-row)
          (Bilinear.value (Current.products p q (r + suc (suc k)) b bound) x y))
        (isSetℕ _ _ Actual.column C.right-column) (isSetℕ _ _ Actual.target-row (C.right-row b row))
      where
      module Actual = L.Right b row bound

    module Left = C.Left lc left-standard
    module Right = C.Right cl right-standard

  open Left public renaming (value to lower-left)
  open Right public renaming (value to lower-right)

  leibniz : (x : fst (P.page k p q)) (y : fst (P.page k r u))
    → fst (Window.down T.Concrete.actual-window) (Bilinear.value (Current.products p q r u total) x y)
      ≡ LeftModuleStr._+_ (snd (Window.lower T.Concrete.actual-window))
        (Bilinear.value lc (fst (Window.down W.Concrete.actual-window) x) y)
        (Bilinear.value cl x (fst (Window.down V.Concrete.actual-window) y))
  leibniz x y = cong (fst (Window.down T.Concrete.actual-window)) (sym (Pair.center-value x y))
    ∙ SignedPairing.leibniz Pair.pairing x y
    ∙ cong (LeftModuleStr._+_ (snd (Window.lower T.Concrete.actual-window))
        (Bilinear.value lc (fst (Window.down W.Concrete.actual-window) x) y))
      (sign-trivial (Window.lower T.Concrete.actual-window)
        (Two.outgoing k (P.page k) page-two (p + r) (q + u))
        (SignedPairing.odd Pair.pairing) _)
