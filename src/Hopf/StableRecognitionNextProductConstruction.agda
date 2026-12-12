{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionNextProductConstruction where

-- A cross-length boundary formula already proves the two next-page
-- kernel conditions. The next product can be the actual homology
-- product itself, with the prescribed long representative formula.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionSignedWindowTransfer using (KernelRespect)
open import Hopf.StableRecognitionNextProductTransfer using (CycleCover)
import Hopf.StableRecognitionKernelRespectFromProduct as Kernel
import Hopf.StableRecognitionNextProductTransfer as Old

module EqualCycles {ℓ : Level} {R : Ring ℓ} (W : Window {R = R}) where
  private
    module H = Homology W
    module C = LeftModuleStr (snd H.Cycles.H₁-module)

  boundary : (x y : H.Cycles.H₁) → x ≡ y → H.Quotient.BoundaryRelated x y
  boundary x y same = LeftModuleStr.0m (snd (Window.upper W)) ,
    (cong (λ z → C._+_ z x) (IsLeftModuleHom.pres0 (snd H.boundary-to-cycles))
      ∙ C.+IdL x ∙ same)

  merely : (x y : H.Cycles.H₁) → x ≡ y → PT.∥ H.Quotient.BoundaryRelated x y ∥₁
  merely x y same = PT.∣ boundary x y same ∣₁

module FromCrossLength {ℓ : Level} {R : Ring ℓ} {W V T : Window {R = R}}
  (p : SignedPairing W V T) (u : CycleCover W) (v : CycleCover V) (w : CycleCover T)
  (raw-next : Bilinear (CycleCover.source u) (CycleCover.source v) (CycleCover.source w))
  (cross-length : ∀ x y → PT.∥ Homology.Quotient.BoundaryRelated T
    (Bilinear.value (FromSigned.cycle-product p)
      (fst (CycleCover.cycle u) x) (fst (CycleCover.cycle v) y))
    (fst (CycleCover.cycle w) (Bilinear.value raw-next x y)) ∥₁) where
  private
    module U = CycleCover u
    module V = CycleCover v
    module T = CycleCover w
    module H = FromSigned p

  product : Bilinear U.H.H-module V.H.H-module T.H.H-module
  product = H.homology-product

  on-representatives : ∀ x y
    → Bilinear.value product (fst U.projection x) (fst V.projection y)
      ≡ fst T.projection (Bilinear.value raw-next x y)
  on-representatives x y = H.product-representative (fst U.cycle x) (fst V.cycle y)
    ∙ PT.rec (SQ.squash/ _ _) (SQ.eq/ _ _) (cross-length x y)

  kernels : KernelRespect U.projection V.projection T.projection raw-next
  kernels = Kernel.from-product U.projection V.projection T.projection raw-next product
    (λ x y → sym (on-representatives x y))

  homology-is-next : ∀ x y
    → Bilinear.value H.homology-product x y ≡ Bilinear.value product x y
  homology-is-next x y = refl

  -- Compatibility with the pre-existing descent-based API. Both
  -- constructions have the same specified value on all representatives.
  module Descended = Old.Transfer p u v w raw-next kernels cross-length

  agrees-with-descent : ∀ x y
    → Bilinear.value product x y ≡ Bilinear.value Descended.product x y
  agrees-with-descent = Descended.homology-is-next
