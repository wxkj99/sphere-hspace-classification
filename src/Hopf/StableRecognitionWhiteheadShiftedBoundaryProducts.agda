{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadShiftedBoundaryProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (Bool; true; not)
open import Cubical.Algebra.Module using (LeftModuleHom)
open import Cubical.Homotopy.Group.Base using (πGr)
import Cubical.Homotopy.Group.LES as LES
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose)
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)
import Hopf.StableRecognitionWhiteheadShiftedArmProducts as Arms
import Hopf.StableRecognitionWhiteheadSectionConnectProduct as Connect
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionIntegralModules as Integers
import Hopf.StableRecognitionLinearCoordinateComposition as Move
import Hopf.StableRecognitionLoopCoordinateSuccessor as Degree
import Hopf.StableRecognitionLESBasicSign as Sign
import Hopf.StableRecognitionIntegralSignCoordinates as Signs
import Hopf.StableRecognitionSmashLoopSecond as SecondLoop

-- The two original arm products are now actual shifted relative
-- products on actual LES boundaries.  Stage and degree changes are
-- specified LinearIso values, and every integral sign remains visible.
module At (B : Type) (F : B → Type) (M N w v u : ℕ)
  (range : 3 ≤ suc w + suc v) (n m : ℕ) where
  private
    a = suc w
    b = suc v
  module A = Arms.At B F M N w v u range (suc n) (suc m)
  module L = Connect.At B F M N (u + a) v u n (suc m)
  module R = Connect.At B F M N w (u + b) u (suc n) m

  left-sign right-sign block-sign : Bool
  left-sign = Sign.odd (suc n)
  block-sign = SecondLoop.odd (suc (suc (suc n)))
  right-sign = Signs.xor (Sign.odd (suc m)) (not block-sign)

  left-degree : LinearIso
    (Integral.π-module L.S.Target A.Left.degree)
    (Integral.π-module L.S.Target L.First.P.degree)
  left-degree = path-iso (cong (Integral.π-module L.S.Target)
    (Degree.height-successor (suc (suc n)) (suc m)))

  right-degree : LinearIso
    (Integral.π-module R.S.Target A.Right.degree)
    (Integral.π-module R.S.Target R.Second.P.degree)
  right-degree = path-iso (cong (Integral.π-module R.S.Target)
    (Degree.height-successor (suc (suc (suc n))) m))

  left-coordinate : LinearIso
    (Integral.π-module L.S.Target L.First.P.degree)
    (Integral.π-module A.S.Target A.P.Left.degree)
  left-coordinate = compose (inverse left-degree) A.left-coordinate

  right-coordinate : LinearIso
    (Integral.π-module R.S.Target R.Second.P.degree)
    (Integral.π-module A.S.Target A.P.Right.degree)
  right-coordinate = compose (inverse right-degree) A.right-coordinate

  left-product : Bilinear (Integral.π-module L.S.X.layer n)
    (Integral.π-module A.Y.layer (suc m)) (Integral.π-module A.S.Target A.P.Left.degree)
  left-product = postcompose L.First.P.bilinear (LinearIso.forward left-coordinate)

  right-product : Bilinear (Integral.π-module A.X.layer (suc n))
    (Integral.π-module R.S.Y.layer m) (Integral.π-module A.S.Target A.P.Right.degree)
  right-product = postcompose R.Second.P.bilinear (LinearIso.forward right-coordinate)

  private
    module Mv = Move.Over {R = Integers.ℤRing}
    module LS = Signs.Maps L.S.Target L.S.Target A.Left.degree L.First.P.degree
    module RS = Signs.Maps R.S.Target R.S.Target A.Right.degree R.Second.P.degree
    module LT = Signs.Maps L.S.Target A.S.Target A.Left.degree A.P.Left.degree
    module RT = Signs.Maps R.S.Target A.S.Target A.Right.degree A.P.Right.degree

    left-degree-value : (x : fst (Integral.π-module L.S.Target A.Left.degree))
      → fst (LinearIso.forward left-degree) x
        ≡ Degree.At.convert L.S.Target (suc (suc n)) (suc m) x
    left-degree-value = Mv.as-subst (cong (Integral.π-module L.S.Target)
      (Degree.height-successor (suc (suc n)) (suc m)))

    right-degree-value : (x : fst (Integral.π-module R.S.Target A.Right.degree))
      → fst (LinearIso.forward right-degree) x
        ≡ Degree.At.convert R.S.Target (suc (suc (suc n))) m x
    right-degree-value = Mv.as-subst (cong (Integral.π-module R.S.Target)
      (Degree.height-successor (suc (suc (suc n))) m))

    left-equation : (x : fst (Integral.π-module (Πᵘ∙ B A.X.upper) (suc n)))
      (y : fst (Integral.π-module A.Y.layer (suc m)))
      → L.First.P.product (fst (LES.πLES.B→fib L.S.X.section-transition (suc n)) x) y
        ≡ Sign.sign left-sign (πGr (suc L.First.P.degree) L.S.Target)
          (fst (LinearIso.forward left-degree) (A.Left.product x y))
    left-equation x y = L.First.boundary x y
      ∙ cong (Sign.sign left-sign (πGr (suc L.First.P.degree) L.S.Target))
        (sym (left-degree-value (A.Left.product x y)))

    right-equation : (x : fst (Integral.π-module A.X.layer (suc n)))
      (y : fst (Integral.π-module (Πᵘ∙ B A.Y.upper) (suc m)))
      → R.Second.P.product x (fst (LES.πLES.B→fib R.S.Y.section-transition (suc m)) y)
        ≡ Sign.sign right-sign (πGr (suc R.Second.P.degree) R.S.Target)
          (fst (LinearIso.forward right-degree) (A.Right.product x y))
    right-equation x y = R.Second.boundary x y
      ∙ cong (λ z → Sign.sign (Sign.odd (suc m)) G (Sign.sign true G z))
        (sym (right-degree-value (Sign.sign block-sign H (A.Right.product x y)))
         ∙ RS.linear (LinearIso.forward right-degree) block-sign (A.Right.product x y))
      ∙ cong (Sign.sign (Sign.odd (suc m)) G)
        (Signs.compose true block-sign G (fst (LinearIso.forward right-degree) (A.Right.product x y)))
      ∙ Signs.compose (Sign.odd (suc m)) (not block-sign) G
        (fst (LinearIso.forward right-degree) (A.Right.product x y))
      where
      G = πGr (suc R.Second.P.degree) R.S.Target
      H = πGr (suc A.Right.degree) R.S.Target

  opaque
    left : (x : fst (Integral.π-module (Πᵘ∙ B A.X.upper) (suc n)))
      (y : fst (Integral.π-module A.Y.layer (suc m)))
      → A.P.Left.product x y
        ≡ Sign.sign left-sign (πGr (suc A.P.Left.degree) A.S.Target)
          (Bilinear.value left-product
            (fst (LES.πLES.B→fib L.S.X.section-transition (suc n)) x) y)
    left x y = A.left x y
      ∙ cong (fst (LinearIso.forward A.left-coordinate))
        (LS.solve left-degree left-sign (A.Left.product x y)
          (L.First.P.product (fst (LES.πLES.B→fib L.S.X.section-transition (suc n)) x) y)
          (left-equation x y))
      ∙ LT.linear (LinearIso.forward A.left-coordinate) left-sign
        (fst (LinearIso.backward left-degree)
          (L.First.P.product (fst (LES.πLES.B→fib L.S.X.section-transition (suc n)) x) y))

    right : (x : fst (Integral.π-module A.X.layer (suc n)))
      (y : fst (Integral.π-module (Πᵘ∙ B A.Y.upper) (suc m)))
      → A.P.Right.product x y
        ≡ Sign.sign right-sign (πGr (suc A.P.Right.degree) A.S.Target)
          (Bilinear.value right-product x
            (fst (LES.πLES.B→fib R.S.Y.section-transition (suc m)) y))
    right x y = A.right x y
      ∙ cong (fst (LinearIso.forward A.right-coordinate))
        (RS.solve right-degree right-sign (A.Right.product x y)
          (R.Second.P.product x (fst (LES.πLES.B→fib R.S.Y.section-transition (suc m)) y))
          (right-equation x y))
      ∙ RT.linear (LinearIso.forward A.right-coordinate) right-sign
        (fst (LinearIso.backward right-degree)
          (R.Second.P.product x (fst (LES.πLES.B→fib R.S.Y.section-transition (suc m)) y)))
