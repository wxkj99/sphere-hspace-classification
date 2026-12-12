{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionSignedWindowPairing where

-- Signed Leibniz formulas on actual module maps supply the cycle and
-- boundary data consumed by the actual homology quotient. Signs are
-- retained over Z; no D term is treated as an F₂ vector space.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; not)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionHomologyPairing

record SignedPairing {ℓ : Level} {R : Ring ℓ} (W V T : Window {R = R}) : Type ℓ where
  private
    module W = Window W
    module V = Window V
    module T = Window T
    module C = LeftModuleStr (snd T.center)
    module L = LeftModuleStr (snd T.lower)
  field
    odd : Bool
    center-center : Bilinear W.center V.center T.center
    upper-center : Bilinear W.upper V.center T.upper
    center-upper : Bilinear W.center V.upper T.upper
    lower-center : Bilinear W.lower V.center T.lower
    center-lower : Bilinear W.center V.lower T.lower
    upper-lower : Bilinear W.upper V.lower T.center
    lower-upper : Bilinear W.lower V.upper T.center
    leibniz : ∀ x y → fst T.down (Bilinear.value center-center x y)
      ≡ L._+_ (Bilinear.value lower-center (fst W.down x) y)
          (fst (sign odd T.lower) (Bilinear.value center-lower x (fst V.down y)))
    boundary-left : ∀ x y → fst T.up (Bilinear.value upper-center x y)
      ≡ C._+_ (Bilinear.value center-center (fst W.up x) y)
          (fst (sign (not odd) T.center) (Bilinear.value upper-lower x (fst V.down y)))
    boundary-right : ∀ x y → fst T.up (Bilinear.value center-upper x y)
      ≡ C._+_ (Bilinear.value lower-upper (fst W.down x) y)
          (fst (sign odd T.center) (Bilinear.value center-center x (fst V.up y)))

module FromSigned {ℓ : Level} {R : Ring ℓ} {W V T : Window {R = R}}
  (p : SignedPairing W V T) where
  private
    module W = Window W
    module V = Window V
    module T = Window T
    module C = LeftModuleStr (snd T.center)
    module L = LeftModuleStr (snd T.lower)
    module p = SignedPairing p
    module CC = Bilinear p.center-center
    module UC = Bilinear p.upper-center
    module CU = Bilinear p.center-upper
    module LC = Bilinear p.lower-center
    module CL = Bilinear p.center-lower
    module UL = Bilinear p.upper-lower
    module LU = Bilinear p.lower-upper
  module HW = Homology W
  module HV = Homology V
  module HT = Homology T

  cycle-zero : (x : HW.Cycles.H₁) (y : HV.Cycles.H₁)
    → fst T.down (CC.value (fst x) (fst y)) ≡ L.0m
  cycle-zero x y = p.leibniz (fst x) (fst y)
    ∙ cong₂ L._+_
        (cong (λ z → LC.value z (fst y)) (snd x) ∙ IsLeftModuleHom.pres0 (LC.left (fst y)))
        (cong (fst (sign p.odd T.lower))
          (cong (CL.value (fst x)) (snd y) ∙ IsLeftModuleHom.pres0 (CL.right (fst x)))
          ∙ IsLeftModuleHom.pres0 (snd (sign p.odd T.lower)))
    ∙ L.+IdL L.0m

  cycle-product : Bilinear HW.Cycles.H₁-module HV.Cycles.H₁-module HT.Cycles.H₁-module
  cycle-product .Bilinear.value x y = CC.value (fst x) (fst y) , cycle-zero x y
  cycle-product .Bilinear.left y .IsLeftModuleHom.pres0 =
    HT.Cycles.cycle-path (IsLeftModuleHom.pres0 (CC.left (fst y)))
  cycle-product .Bilinear.left y .IsLeftModuleHom.pres+ x x' =
    HT.Cycles.cycle-path (IsLeftModuleHom.pres+ (CC.left (fst y)) (fst x) (fst x'))
  cycle-product .Bilinear.left y .IsLeftModuleHom.pres- x =
    HT.Cycles.cycle-path (IsLeftModuleHom.pres- (CC.left (fst y)) (fst x))
  cycle-product .Bilinear.left y .IsLeftModuleHom.pres⋆ r x =
    HT.Cycles.cycle-path (IsLeftModuleHom.pres⋆ (CC.left (fst y)) r (fst x))
  cycle-product .Bilinear.right x .IsLeftModuleHom.pres0 =
    HT.Cycles.cycle-path (IsLeftModuleHom.pres0 (CC.right (fst x)))
  cycle-product .Bilinear.right x .IsLeftModuleHom.pres+ y y' =
    HT.Cycles.cycle-path (IsLeftModuleHom.pres+ (CC.right (fst x)) (fst y) (fst y'))
  cycle-product .Bilinear.right x .IsLeftModuleHom.pres- y =
    HT.Cycles.cycle-path (IsLeftModuleHom.pres- (CC.right (fst x)) (fst y))
  cycle-product .Bilinear.right x .IsLeftModuleHom.pres⋆ r y =
    HT.Cycles.cycle-path (IsLeftModuleHom.pres⋆ (CC.right (fst x)) r (fst y))

  pairing : CyclePairing W V T
  pairing .CyclePairing.cycles = cycle-product
  pairing .CyclePairing.left-boundary a y = UC.value a (fst y)
  pairing .CyclePairing.right-boundary x b = fst (sign p.odd T.upper) (CU.value (fst x) b)
  pairing .CyclePairing.left-boundary-law a y = HT.Cycles.cycle-path
    (p.boundary-left a (fst y)
      ∙ cong (C._+_ (CC.value (fst W.up a) (fst y)))
          (cong (fst (sign (not p.odd) T.center))
            (cong (UL.value a) (snd y) ∙ IsLeftModuleHom.pres0 (UL.right a))
            ∙ IsLeftModuleHom.pres0 (snd (sign (not p.odd) T.center)))
      ∙ C.+IdR (CC.value (fst W.up a) (fst y)))
  pairing .CyclePairing.right-boundary-law x b = HT.Cycles.cycle-path
    (sign-natural p.odd T.up (CU.value (fst x) b)
      ∙ cong (fst (sign p.odd T.center))
          (p.boundary-right (fst x) b
            ∙ cong (λ z → C._+_ z (fst (sign p.odd T.center) (CC.value (fst x) (fst V.up b))))
                (cong (λ z → LU.value z b) (snd x) ∙ IsLeftModuleHom.pres0 (LU.left b))
            ∙ C.+IdL (fst (sign p.odd T.center) (CC.value (fst x) (fst V.up b))))
      ∙ sign-square p.odd T.center (CC.value (fst x) (fst V.up b)))

  module H = Hopf.StableRecognitionHomologyPairing.Induced pairing

  homology-product : Bilinear HW.H-module HV.H-module HT.H-module
  homology-product = H.bilinear

  product-representative : ∀ x y
    → Bilinear.value homology-product (HW.cycle-class x) (HV.cycle-class y)
      ≡ HT.cycle-class (CC.value (fst x) (fst y) , cycle-zero x y)
  product-representative x y = refl
