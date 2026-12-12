{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashConnectProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (true)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; GrIso-πΩ-π)
import Cubical.Homotopy.Group.LES as LES
import Hopf.StableRecognitionLESBoundaryNaturality as Basic
import Hopf.StableRecognitionLESBasicSign as Sign
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionSmashPairingInputNaturality as Input
import Hopf.StableRecognitionSmashRelativeSigns as Signs
import Hopf.StableRecognitionSmashLoopFirst as FirstLoop
import Hopf.StableRecognitionSmashLoopSecond as SecondLoop
import Hopf.StableRecognitionSmashLoopFirstProduct as FirstProduct
import Hopf.StableRecognitionSmashLoopSecondProduct as SecondProduct
import Hopf.StableRecognitionLoopCoordinateSuccessor as Coordinates

-- A complete pointed connecting-input square yields the actual
-- integral product on LES boundaries.  The assumptions below are
-- maps of spaces, not merely equations on pointwise homotopy groups.
module First (X₁ X₀ Y Z : Pointed₀) (f : X₁ →∙ X₀)
  (μ : fiber∙ f ⋀∙ Y →∙ Ω Z) (ν : X₀ ⋀∙ Y →∙ Z)
  (comparison : μ ∘∙ (Basic.basic f ⋀→∙ idfun∙ Y)
    ≡ FirstLoop.At.loop-first X₀ Y Z ν)
  (n m : ℕ) where
  module P = Relative.At (fiber∙ f) Y Z μ n m
  module Ordinary = Integral.At X₀ Y Z ν (suc n) m
  private
    module I = Input.RelativeFirst (Ω X₀) (fiber∙ f) Y Z (Basic.basic f) μ n m
    module L = FirstProduct.At X₀ Y Z ν n m
    module C = Coordinates.At Z
    module S = Signs.At (fiber∙ f) Y Z μ n m
    module B = Sign.At f
    coordinate = GrIso-πΩ-π {A = X₀} (suc n)

  on-basic : (x : fst (Integral.π-module (Ω X₀) n))
    (y : fst (Integral.π-module Y m))
    → P.product (fst (πHom (suc n) (Basic.basic f)) x) y
      ≡ C.convert (suc (suc n)) m
        (Ordinary.product (Iso.fun (fst coordinate) x) y)
  on-basic x y = sym (I.product x y)
    ∙ cong (λ h → Relative.At.product (Ω X₀) Y Z h n m x y) comparison
    ∙ L.product x y

  private
    boundary-coordinate : (x : fst (Integral.π-module X₀ (suc n)))
      → fst (LES.πLES.B→fib f (suc n)) x
        ≡ Sign.sign (Sign.odd (suc n)) (πGr (suc n) (fiber∙ f))
          (fst (πHom (suc n) (Basic.basic f)) (Iso.inv (fst coordinate) x))
    boundary-coordinate x = cong (fst (LES.πLES.B→fib f (suc n)))
        (sym (Iso.sec (fst coordinate) x))
      ∙ B.boundary-coordinate (suc n) (Iso.inv (fst coordinate) x)

  boundary : (x : fst (Integral.π-module X₀ (suc n)))
    (y : fst (Integral.π-module Y m))
    → P.product (fst (LES.πLES.B→fib f (suc n)) x) y
      ≡ Sign.sign (Sign.odd (suc n)) (πGr (suc P.degree) Z)
        (C.convert (suc (suc n)) m (Ordinary.product x y))
  boundary x y = cong (λ z → P.product z y) (boundary-coordinate x)
    ∙ S.left (Sign.odd (suc n))
        (fst (πHom (suc n) (Basic.basic f)) (Iso.inv (fst coordinate) x)) y
    ∙ cong (Sign.sign (Sign.odd (suc n)) (πGr (suc P.degree) Z))
      (on-basic (Iso.inv (fst coordinate) x) y
       ∙ cong (λ z → C.convert (suc (suc n)) m (Ordinary.product z y))
         (Iso.sec (fst coordinate) x))

-- The second canonical connecting input has one actual output-loop
-- inversion.  The separate block-exchange sign from looping the right
-- input is retained as well, along with the exact degree transport.
module Second (X Y₁ Y₀ Z : Pointed₀) (f : Y₁ →∙ Y₀)
  (μ : X ⋀∙ fiber∙ f →∙ Ω Z) (ν : X ⋀∙ Y₀ →∙ Z)
  (comparison : μ ∘∙ (idfun∙ X ⋀→∙ Basic.basic f)
    ≡ Basic.inverse-loop Z ∘∙ SecondLoop.At.loop-second X Y₀ Z ν)
  (n m : ℕ) where
  module P = Relative.At X (fiber∙ f) Z μ n m
  module Ordinary = Integral.At X Y₀ Z ν n (suc m)
  private
    module I = Input.RelativeSecond X (Ω Y₀) (fiber∙ f) Z (Basic.basic f) μ n m
    module L = SecondProduct.At X Y₀ Z ν n m
    module C = Coordinates.At Z
    module S = Signs.At X (fiber∙ f) Z μ n m
    module N = Signs.At.Output X (Ω Y₀) Z
      (SecondLoop.At.loop-second X Y₀ Z ν) n m true
    module B = Sign.At f
    coordinate = GrIso-πΩ-π {A = Y₀} (suc m)

  on-basic : (x : fst (Integral.π-module X n))
    (y : fst (Integral.π-module (Ω Y₀) m))
    → P.product x (fst (πHom (suc m) (Basic.basic f)) y)
      ≡ Sign.sign true (πGr (suc P.degree) Z)
        (C.convert (suc (suc n)) m
          (Sign.sign (SecondLoop.odd (suc (suc n))) (πGr (suc Ordinary.degree) Z)
            (Ordinary.product x (Iso.fun (fst coordinate) y))))
  on-basic x y = sym (I.product x y)
    ∙ cong (λ h → Relative.At.product X (Ω Y₀) Z h n m x y) comparison
    ∙ N.product x y
    ∙ cong (Sign.sign true (πGr (suc P.degree) Z)) (L.product x y)

  private
    boundary-coordinate : (y : fst (Integral.π-module Y₀ (suc m)))
      → fst (LES.πLES.B→fib f (suc m)) y
        ≡ Sign.sign (Sign.odd (suc m)) (πGr (suc m) (fiber∙ f))
          (fst (πHom (suc m) (Basic.basic f)) (Iso.inv (fst coordinate) y))
    boundary-coordinate y = cong (fst (LES.πLES.B→fib f (suc m)))
        (sym (Iso.sec (fst coordinate) y))
      ∙ B.boundary-coordinate (suc m) (Iso.inv (fst coordinate) y)

  boundary : (x : fst (Integral.π-module X n))
    (y : fst (Integral.π-module Y₀ (suc m)))
    → P.product x (fst (LES.πLES.B→fib f (suc m)) y)
      ≡ Sign.sign (Sign.odd (suc m)) (πGr (suc P.degree) Z)
        (Sign.sign true (πGr (suc P.degree) Z)
          (C.convert (suc (suc n)) m
            (Sign.sign (SecondLoop.odd (suc (suc n))) (πGr (suc Ordinary.degree) Z)
              (Ordinary.product x y))))
  boundary x y = cong (P.product x) (boundary-coordinate y)
    ∙ S.right (Sign.odd (suc m)) x
        (fst (πHom (suc m) (Basic.basic f)) (Iso.inv (fst coordinate) y))
    ∙ cong (Sign.sign (Sign.odd (suc m)) (πGr (suc P.degree) Z))
      (on-basic x (Iso.inv (fst coordinate) y)
       ∙ cong (λ z → Sign.sign true (πGr (suc P.degree) Z)
           (C.convert (suc (suc n)) m
             (Sign.sign (SecondLoop.odd (suc (suc n))) (πGr (suc Ordinary.degree) Z)
               (Ordinary.product x z))))
         (Iso.sec (fst coordinate) y))
