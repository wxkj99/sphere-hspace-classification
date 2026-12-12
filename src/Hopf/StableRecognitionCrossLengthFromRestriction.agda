{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionCrossLengthFromRestriction where

-- Compare the two current cycles via a common original representative.
-- The old page product is already constructed. The old cycle product
-- and the next raw product have the same value in the initial module.
-- Faithfulness there gives equality before taking the next quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionNextProductTransfer using (CycleCover)
open import Hopf.StableRecognitionFiniteComparison using (Injective)
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
import Hopf.StableRecognitionNextProductConstruction as Next

module FromOriginal {ℓ : Level} {R : Ring ℓ} {W V T : Window {R = R}}
  (p : SignedPairing W V T) (u : CycleCover W) (v : CycleCover V) (w : CycleCover T)
  {ZA ZB ZC OA OB OC : LeftModule R ℓ}
  (pageA : LeftModuleHom ZA (Window.center W))
  (pageB : LeftModuleHom ZB (Window.center V))
  (pageC : LeftModuleHom ZC (Window.center T))
  (i : LeftModuleHom ZA OA) (j : LeftModuleHom ZB OB) (k : LeftModuleHom ZC OC)
  (faithful : Injective (fst k))
  (original : Bilinear OA OB OC) (cycles : Bilinear ZA ZB ZC)
  (cycles-original : ∀ x y → fst k (Bilinear.value cycles x y)
    ≡ Bilinear.value original (fst i x) (fst j y))
  (cycles-page : ∀ x y → fst pageC (Bilinear.value cycles x y)
    ≡ Bilinear.value (SignedPairing.center-center p) (fst pageA x) (fst pageB y))
  (previousA : LeftModuleHom (CycleCover.source u) ZA)
  (previousB : LeftModuleHom (CycleCover.source v) ZB)
  (previousC : LeftModuleHom (CycleCover.source w) ZC)
  (valueA : ∀ x → fst pageA (fst previousA x) ≡ fst (fst (CycleCover.cycle u) x))
  (valueB : ∀ y → fst pageB (fst previousB y) ≡ fst (fst (CycleCover.cycle v) y))
  (valueC : ∀ z → fst pageC (fst previousC z) ≡ fst (fst (CycleCover.cycle w) z))
  (raw-next : Bilinear (CycleCover.source u) (CycleCover.source v) (CycleCover.source w))
  (restriction : ∀ x y → fst k (fst previousC (Bilinear.value raw-next x y))
    ≡ Bilinear.value original (fst i (fst previousA x)) (fst j (fst previousB y))) where
  private
    module H = Homology T
    module Product = FromSigned p

  same-original : ∀ x y → Bilinear.value cycles (fst previousA x) (fst previousB y)
    ≡ fst previousC (Bilinear.value raw-next x y)
  same-original x y = faithful _ _
    (cycles-original (fst previousA x) (fst previousB y) ∙ sym (restriction x y))

  same-cycle : ∀ x y → Bilinear.value Product.cycle-product
    (fst (CycleCover.cycle u) x) (fst (CycleCover.cycle v) y)
    ≡ fst (CycleCover.cycle w) (Bilinear.value raw-next x y)
  same-cycle x y = H.Cycles.cycle-path
    (cong₂ (Bilinear.value (SignedPairing.center-center p)) (sym (valueA x)) (sym (valueB y))
      ∙ sym (cycles-page (fst previousA x) (fst previousB y))
      ∙ cong (fst pageC) (same-original x y)
      ∙ valueC (Bilinear.value raw-next x y))

  cross-length : ∀ x y → PT.∥ H.Quotient.BoundaryRelated
    (Bilinear.value Product.cycle-product (fst (CycleCover.cycle u) x) (fst (CycleCover.cycle v) y))
    (fst (CycleCover.cycle w) (Bilinear.value raw-next x y)) ∥₁
  cross-length x y = Next.EqualCycles.merely T _ _ (same-cycle x y)

  module Result = Next.FromCrossLength p u v w raw-next cross-length

  represented-next : ProductData (CycleCover.projection u) (CycleCover.projection v)
    (CycleCover.projection w) raw-next
  represented-next .ProductData.short-product = Result.product
  represented-next .ProductData.restrict-product x y = sym (Result.on-representatives x y)
