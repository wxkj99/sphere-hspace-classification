{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionNextProductTransfer where

-- Cross-length compatibility is an actual boundary witness between
-- specified current cycles. It implies H-product = next product after
-- descent through the actual surjective next-page cycle covers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionSignedWindowTransfer using (KernelRespect)
import Hopf.StableRecognitionSurjectiveDescent as Cover
import Hopf.StableRecognitionSurjectiveBilinearDescent as Descent

record CycleCover {ℓ : Level} {R : Ring ℓ} (W : Window {R = R}) : Type (ℓ-suc ℓ) where
  module H = Homology W
  field
    source : LeftModule R ℓ
    cycle : LeftModuleHom source H.Cycles.H₁-module

  projection : LeftModuleHom source H.H-module
  projection = compLeftModuleHom cycle H.Quotient.class-map

  field
    onto : isSurjection (fst projection)

module Transfer {ℓ : Level} {R : Ring ℓ} {W V T : Window {R = R}}
  (p : SignedPairing W V T) (u : CycleCover W) (v : CycleCover V) (w : CycleCover T)
  (next : Bilinear (CycleCover.source u) (CycleCover.source v) (CycleCover.source w))
  (kernels : KernelRespect (CycleCover.projection u) (CycleCover.projection v)
    (CycleCover.projection w) next)
  (compatible : ∀ x y → PT.∥ Homology.Quotient.BoundaryRelated T
    (Bilinear.value (FromSigned.cycle-product p)
      (fst (CycleCover.cycle u) x) (fst (CycleCover.cycle v) y))
    (fst (CycleCover.cycle w) (Bilinear.value next x y)) ∥₁) where
  module U = CycleCover u
  module V = CycleCover v
  module W = CycleCover w
  module H = FromSigned p
  module UC = Cover.Cover U.projection U.onto
  module VC = Cover.Cover V.projection V.onto
  module Next = Descent.Both U.projection U.onto V.projection V.onto
    (Descent.postcompose next W.projection) (KernelRespect.left kernels) (KernelRespect.right kernels)

  product : Bilinear U.H.H-module V.H.H-module W.H.H-module
  product = Next.product

  on-representatives : ∀ x y
    → Bilinear.value H.homology-product (fst U.projection x) (fst V.projection y)
      ≡ Bilinear.value product (fst U.projection x) (fst V.projection y)
  on-representatives x y = H.product-representative (fst U.cycle x) (fst V.cycle y)
    ∙ PT.rec (SQ.squash/ _ _) (SQ.eq/ _ _) (compatible x y)
    ∙ sym (Next.on-representatives x y)

  homology-is-next : ∀ x y → Bilinear.value H.homology-product x y ≡ Bilinear.value product x y
  homology-is-next = UC.elimProp (λ _ → isPropΠ (λ _ → SQ.squash/ _ _))
    (λ x → VC.elimProp (λ _ → SQ.squash/ _ _) (on-representatives x))
