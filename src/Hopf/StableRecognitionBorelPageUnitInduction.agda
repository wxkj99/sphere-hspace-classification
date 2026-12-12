{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPageUnitInduction where

-- Actual unit induction for the SAME fixed-offset finite products.
-- Only the genuine initial-page unit law remains an input.  Every
-- successor uses the already constructed signed window, original
-- quotient coordinates and original retained unit cycle.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing using (SignedPairing)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionFinitePageProducts as Products
import Hopf.StableRecognitionFinitePageWindowPairingBounds as Windows
import Hopf.StableRecognitionBorelUnitSurvivors as Units
import Hopf.StableRecognitionHomologyLeftUnit as HomologyUnit

module At (m : ℕ) (positive : 0 < m) (D : ℕ) where
  private
    B = EM∙ ℤ/2 (suc m)
    F = Path.At.Fiber B
    module P = Finite.At (typ B) F D
    module U = Units.At m positive D
    module Product (s : ℕ) (pages : s ≤ guard D) = Products.At (typ B) F D s pages

  LeftUnit : (s : ℕ) → s ≤ guard D → Type
  LeftUnit s pages = (p q : ℕ) (total : p + q ≤ guard D)
    (y : fst (P.page s p q))
    → Bilinear.value (Product.products s pages 0 0 p q total) (U.unit s pages) y ≡ y

  module Step (s : ℕ) (pages : suc s ≤ guard D)
    (previous : LeftUnit s (<-weaken pages)) where
    private
      module Unit = U.Step s pages
      module V (p q : ℕ) (total : p + q ≤ guard D) = P.Step s p q pages total
      module W (p q : ℕ) (total : p + q ≤ guard D) =
        Windows.At (typ B) F D s pages 0 0 p q total zero-≤ total

      center-left : (p q : ℕ) (total : p + q ≤ guard D)
        (y : fst (P.page s p q))
        → Bilinear.value (SignedPairing.center-center
            (W.pairing p q total)) (fst Unit.cycle) y ≡ y
      center-left p q total y = W.center-value p q total (fst Unit.cycle) y
        ∙ previous p q total y

      module H (p q : ℕ) (total : p + q ≤ guard D) =
        HomologyUnit.Signed (W.pairing p q total) Unit.cycle (center-left p q total)

      module Next (p q : ℕ) (total : p + q ≤ guard D) = H.WithNext p q total
        Unit.Actual.next-page-coordinates (V.next-page-coordinates p q total)
        (Product.products (suc s) pages 0 0 p q total)
        (U.unit (suc s) pages) Unit.next
        (λ x y → sym (W.homology-is-next p q total x y))

    result : LeftUnit (suc s) pages
    result p q total = Next.next-left p q total

  module FromInitial (initial : LeftUnit 0 zero-≤) where
    left-unit : (s : ℕ) (pages : s ≤ guard D) → LeftUnit s pages
    left-unit zero pages = subst (LeftUnit 0) (isProp≤ zero-≤ pages) initial
    left-unit (suc s) pages = Step.result s pages (left-unit s (<-weaken pages))
