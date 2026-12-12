{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedGeometricProducts where

-- Actual geometric products in all seven windows and at the next
-- length.  Their existence, bilinearity, coordinates, and target-page
-- exponent two are all instantiated.  The outstanding hypotheses are
-- exactly the actual signed boundary identities, page kernels, and
-- the actual cross-length boundary witness.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
import Hopf.StableRecognitionSignedWindowTransfer as KernelAPI
import Hopf.StableRecognitionCharacteristicTwoWindowTransfer as TransferAPI
import Hopf.StableRecognitionNextProductTransfer as NextTransfer
import Hopf.StableRecognitionNextProductConstruction as NextConstruction
import Hopf.StableRecognitionDerivedLongRelativeDifferential as Relative
import Hopf.StableRecognitionDerivedLongRelativeNextCycle as NextCycle
import Hopf.StableRecognitionDerivedLongRelativeProducts as Geometry
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionDerivedTowerExponentTwo as Characteristic
import Hopf.StableRecognitionDerivedPairingIndices as Indices

module At (B : Type) (F : B → Type) (M N s a b k l : ℕ) where
  private
    module I = Indices.Window s a b k l
    module W = Relative.Sections.WindowAt B F M s a k
    module V = Relative.Sections.WindowAt B F N s b l
    module T = Relative.Sections.WindowAt B F (M + N) s I.c I.m
    module Raw = Geometry.Sections.Native B F M N s a b k l
    module PW = Pages.Sections B F M
    module PV = Pages.Sections B F N
    module TargetPages = Pages.Sections B F (M + N)
    module Two = Characteristic.Sections B F (M + N)
    module NW = NextCycle.Sections.At B F M s a k
    module NV = NextCycle.Sections.At B F N s b l
    module NT = NextCycle.Sections.At B F (M + N) s I.c I.m

    W-surjective : KernelAPI.Surjective W.cover
    W-surjective .KernelAPI.Surjective.upper = W.upper-onto
    W-surjective .KernelAPI.Surjective.center = W.center-onto
    W-surjective .KernelAPI.Surjective.lower = W.lower-onto

    V-surjective : KernelAPI.Surjective V.cover
    V-surjective .KernelAPI.Surjective.upper = V.upper-onto
    V-surjective .KernelAPI.Surjective.center = V.center-onto
    V-surjective .KernelAPI.Surjective.lower = V.lower-onto

  products : TransferAPI.Products W.raw V.raw T.raw
  products .TransferAPI.Products.cc = Raw.cc
  products .TransferAPI.Products.uc = Raw.uc
  products .TransferAPI.Products.cu = Raw.cu
  products .TransferAPI.Products.lc = Raw.lc
  products .TransferAPI.Products.cl = Raw.cl
  products .TransferAPI.Products.ul = Raw.ul
  products .TransferAPI.Products.lu = Raw.lu

  RawBoundaryLaws : Type
  RawBoundaryLaws = TransferAPI.RawLaws products

  KernelCompatibility : Type
  KernelCompatibility = TransferAPI.Compatible W.cover V.cover T.cover products

  next-raw-product : Bilinear (NextTransfer.CycleCover.source NW.cover)
    (NextTransfer.CycleCover.source NV.cover) (NextTransfer.CycleCover.source NT.cover)
  next-raw-product = Geometry.Sections.reindex B F M N (suc s)
    a b k l I.c I.m I.next-stage I.next-degree

  NextKernelCompatibility : Type
  NextKernelCompatibility = KernelAPI.KernelRespect
    (NextTransfer.CycleCover.projection NW.cover) (NextTransfer.CycleCover.projection NV.cover)
    (NextTransfer.CycleCover.projection NT.cover) next-raw-product

  module FromGeometry (laws : RawBoundaryLaws) (kernels : KernelCompatibility) (odd : Bool) where
    private
      module Transfer = TransferAPI.Transfer W.cover W-surjective V.cover V-surjective T.cover
        products laws kernels
        (Two.all-pages s (I.h + I.c) (suc I.m))
        (Two.all-pages s (I.h + (I.h + I.c)) I.m) odd

    pairing : SignedPairing (PW.window s a k) (PV.window s b l) (TargetPages.window s I.c I.m)
    pairing = Transfer.pairing

    homology-product : Bilinear (Homology.H-module (PW.window s a k))
      (Homology.H-module (PV.window s b l)) (Homology.H-module (TargetPages.window s I.c I.m))
    homology-product = Transfer.OnHomology.homology-product

    CrossLength : Type
    CrossLength = ∀ x y → PT.∥ Homology.Quotient.BoundaryRelated (TargetPages.window s I.c I.m)
      (Bilinear.value (FromSigned.cycle-product pairing) (fst NW.cycle x) (fst NV.cycle y))
      (fst NT.cycle (Bilinear.value next-raw-product x y)) ∥₁

    -- CrossLength already forces the next representative formula and
    -- therefore both next-kernel conditions. The actual next product
    -- can be the actual H-product, avoiding redundant geometric input.
    module CanonicalNext (cross-length : CrossLength) where
      private
        module Result = NextConstruction.FromCrossLength pairing NW.cover NV.cover NT.cover
          next-raw-product cross-length

      next-product : Bilinear (PW.E (suc s) a k) (PV.E (suc s) b l) (TargetPages.E (suc s) I.c I.m)
      next-product = Result.product

      next-kernels : NextKernelCompatibility
      next-kernels = Result.kernels

      representative-formula : ∀ x y
        → Bilinear.value next-product
          (fst (NextTransfer.CycleCover.projection NW.cover) x)
          (fst (NextTransfer.CycleCover.projection NV.cover) y)
          ≡ fst (NextTransfer.CycleCover.projection NT.cover) (Bilinear.value next-raw-product x y)
      representative-formula = Result.on-representatives

      homology-is-next : ∀ x y
        → Bilinear.value homology-product x y ≡ Bilinear.value next-product x y
      homology-is-next = Result.homology-is-next

    module AcrossLength (next-kernels : NextKernelCompatibility) (cross-length : CrossLength) where
      private
        module Result = NextTransfer.Transfer pairing NW.cover NV.cover NT.cover
          next-raw-product next-kernels cross-length

      next-product : Bilinear (PW.E (suc s) a k) (PV.E (suc s) b l) (TargetPages.E (suc s) I.c I.m)
      next-product = Result.product

      homology-is-next : ∀ x y
        → Bilinear.value homology-product x y ≡ Bilinear.value next-product x y
      homology-is-next = Result.homology-is-next
