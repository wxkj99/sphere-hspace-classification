{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadSectionBoundaryProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Algebra.Group using (GroupStr)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; GrIso-πΩ-π)
import Cubical.Homotopy.Group.LES as LES
import Hopf.StableRecognitionDependentFiberAction as Action
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadLongUpperCorner as Upper
import Hopf.StableRecognitionWhiteheadUpperBoundary as PointBoundary
import Hopf.StableRecognitionWhiteheadSectionBoundary as Boundary
import Hopf.StableRecognitionWhiteheadSectionArmFactorization as Factor
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionSmashUniversalProduct as Universal
import Hopf.StableRecognitionSmashPairingPostNaturality as Post
import Hopf.StableRecognitionSmashPairingInputNaturality as Input
import Hopf.StableRecognitionLESBasicSign as Sign

-- Integral boundary of the ORIGINAL relative section product, in the
-- original sphere and loop coordinates.  Both arms are the actual
-- one-fiber products from the common upper corner.  No exponent-two
-- assumption, canonical-product replacement, or pointwise π assembly
-- occurs in this calculation.
module At (B : Type) (F : B → Type) (M N a v u : ℕ)
  (range : 3 ≤ a + suc v) (n m : ℕ) where
  private
    b = suc v
    t = suc u
    module S = Sections.At B F M N a b t
    module X = Sections.Layer B F M a t
    module Y = Sections.Layer B F N b t
    module Z = Sections.Layer B F (M + N) (a + b) t
    module D = Boundary.At B F M N a v u range
    module A = Factor.At B F M N a v u range
    module C (z : B) = Cube.At (F z) M N a b t
    module U (z : B) = Upper.At (F z) M N a b t
    module P (z : B) = PointBoundary.At (F z) M N a v u range
    module H = Action.At B (λ z → U.upper-space z) (λ z → typ (C.C₁ z))
      (λ z → fst (U.r z))

  homogeneous : isHomogeneous D.Target
  homogeneous = H.homogeneous P.homogeneous

  include-left : X.layer →∙ Πᵘ∙ B X.upper
  include-left = fst , refl

  include-right : Y.layer →∙ Πᵘ∙ B Y.upper
  include-right = fst , refl

  module Original = Relative.At X.layer Y.layer Z.layer S.pairing n m
  module Left = Integral.At (Πᵘ∙ B X.upper) Y.layer D.Target A.left-one n m
  module Right = Integral.At X.layer (Πᵘ∙ B Y.upper) D.Target A.right-one n m

  private
    module V = Universal.At X.layer Y.layer n m
    module UP = V.Loops D.Stage D.actual-projection
    module UL = V.To D.Target D.left-arm homogeneous
    module UR = V.To D.Target D.right-arm homogeneous
    module PI = Post.RelativeAt X.layer Y.layer Z.layer D.Stage
      S.pairing D.include n m
    module LP = Input.First.InDegree X.layer (Πᵘ∙ B X.upper) Y.layer D.Target
      include-left A.left-one homogeneous n m
    module RP = Input.Second.InDegree X.layer Y.layer (Πᵘ∙ B Y.upper) D.Target
      include-right A.right-one homogeneous n m
    module G = GroupStr (snd (πGr (suc Left.degree) D.Target))
    module DB = D.OnHomotopy (suc Left.degree)

    left-factorization : D.left-arm
      ≡ A.left-one ∘∙ (include-left ⋀→∙ idfun∙ Y.layer)
    left-factorization = A.left-factorization
      ∙ ⋀→∙Homogeneous≡ homogeneous (λ x y → refl)

    right-factorization : D.right-arm
      ≡ A.right-one ∘∙ (idfun∙ X.layer ⋀→∙ include-right)
    right-factorization = A.right-factorization
      ∙ ⋀→∙Homogeneous≡ homogeneous (λ x y → refl)

    left-value : (x : fst (Integral.π-module X.layer n))
      (y : fst (Integral.π-module Y.layer m))
      → fst (πHom (suc Left.degree) D.left-arm) (V.Universal.product x y)
        ≡ Left.product (fst (πHom (suc n) include-left) x) y
    left-value x y = sym (UL.product x y)
      ∙ cong (λ h → Integral.At.product X.layer Y.layer D.Target h n m x y)
        left-factorization
      ∙ LP.product x y

    right-value : (x : fst (Integral.π-module X.layer n))
      (y : fst (Integral.π-module Y.layer m))
      → fst (πHom (suc Right.degree) D.right-arm) (V.Universal.product x y)
        ≡ Right.product x (fst (πHom (suc m) include-right) y)
    right-value x y = sym (UR.product x y)
      ∙ cong (λ h → Integral.At.product X.layer Y.layer D.Target h n m x y)
        right-factorization
      ∙ RP.product x y

    projection : (x : fst (Integral.π-module X.layer n))
      (y : fst (Integral.π-module Y.layer m))
      → fst (πHom (suc Original.degree) D.include) (Original.product x y)
        ≡ Iso.fun (fst (GrIso-πΩ-π {A = D.Stage} (suc Left.degree)))
          (fst (πHom (suc Left.degree) D.actual-projection)
            (V.Universal.product x y))
    projection x y = sym (PI.product x y) ∙ UP.product x y

  boundary : (x : fst (Integral.π-module X.layer n))
    (y : fst (Integral.π-module Y.layer m))
    → fst (LES.πLES.B→fib D.transition (suc Left.degree))
        (fst (πHom (suc Original.degree) D.include) (Original.product x y))
      ≡ Sign.sign (Sign.odd (suc Left.degree)) (πGr (suc Left.degree) D.Target)
        (G._·_
          (G.inv (Left.product (fst (πHom (suc n) include-left) x) y))
          (Right.product x (fst (πHom (suc m) include-right) y)))
  boundary x y =
    cong (fst (LES.πLES.B→fib D.transition (suc Left.degree))) (projection x y)
    ∙ DB.les-boundary-as-two-arms (V.Universal.product x y)
    ∙ cong (Sign.sign (Sign.odd (suc Left.degree)) (πGr (suc Left.degree) D.Target))
      (cong₂ G._·_ (cong G.inv (left-value x y)) (right-value x y))
