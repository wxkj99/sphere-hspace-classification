{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadLongLeibniz where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm)
open import Cubical.Algebra.Module
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Hopf.StableRecognitionBilinear using (Bilinear; sign)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose)
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)
open import Hopf.StableRecognitionFiniteComparison using (Injective)
import Hopf.StableRecognitionIntegralModules as Integers
import Hopf.StableRecognitionWhiteheadLongIntegralPairing as Original
import Hopf.StableRecognitionWhiteheadLongProductCoordinates as ProductCoordinates
import Hopf.StableRecognitionWhiteheadLongRestriction as Restriction
import Hopf.StableRecognitionWhiteheadLongDifferential as Differential
import Hopf.StableRecognitionDerivedProductCoordinates as Family
import Hopf.StableRecognitionWhiteheadSectionLeibniz as Strict
import Hopf.StableRecognitionLoopCoordinateSuccessor as Degree
import Hopf.StableRecognitionCharacteristicTwoWindowTransfer as Signed
import Hopf.StableRecognitionSignedEquationCoordinates as Equation

-- Integral Leibniz in the ORIGINAL literal long-fiber groups.  Every
-- product is the original LongIntegralPairing.Actual.bilinear, followed
-- only by the displayed degree and stage coordinates.  The three signs
-- are those proved for the strict section maps, with no char-2 erasure.
module At (B : Type) (F : B → Type) (M N w v s : ℕ)
  (range : 3 ≤ suc w + suc v) (n m : ℕ) where
  a b t : ℕ
  a = suc w
  b = suc v
  t = suc s
  private
    module S = Strict.At B F M N w v s range n m
    module X = Family.Family B F M s
    module Y = Family.Family B F N s
    module Z = Family.Family B F (M + N) s
    module DX = Differential.At B F M s
    module DY = Differential.At B F N s
    module DZ = Differential.At B F (M + N) s
    module O = Original.Actual B F M N a b s (suc n) (suc m)
    module L = Original.Actual B F M N (t + a) b s n (suc m)
    module R = Original.Actual B F M N a (t + b) s (suc n) m
    module OC = ProductCoordinates.At B F M N a b s (suc n) (suc m)
    module LC = ProductCoordinates.At B F M N (t + a) b s n (suc m)
    module RC = ProductCoordinates.At B F M N a (t + b) s (suc n) m

  degree : ℕ
  degree = S.P.Left.degree

  target-index left-index right-index : Family.Index
  target-index = t + (a + b) , degree
  left-index = (t + a) + b , L.degree
  right-index = a + (t + b) , R.degree

  left-degree : Path Family.Index ((t + a) + b , degree) left-index
  left-degree i = (t + a) + b , Degree.height-successor (suc (suc n)) (suc m) i

  left-stage : Path Family.Index ((t + a) + b , degree) target-index
  left-stage i = sym (+-assoc t a b) i , degree

  right-degree : Path Family.Index (a + (t + b) , degree) right-index
  right-degree i = a + (t + b) , Degree.height-successor (suc (suc (suc n))) m i

  right-stage : Path Family.Index (a + (t + b) , degree) target-index
  right-stage i = (+-assoc a t b ∙ cong (_+ b) (+-comm a t) ∙ sym (+-assoc t a b)) i , degree

  left-coordinate : LinearIso (Z.original left-index) (Z.original target-index)
  left-coordinate = compose (inverse (path-iso (cong Z.original left-degree)))
    (path-iso (cong Z.original left-stage))

  right-coordinate : LinearIso (Z.original right-index) (Z.original target-index)
  right-coordinate = compose (inverse (path-iso (cong Z.original right-degree)))
    (path-iso (cong Z.original right-stage))

  Target : LeftModule Integers.ℤRing ℓ-zero
  Target = Z.original target-index

  product : Bilinear (X.original (a , suc n)) (Y.original (b , suc m))
    (Z.original (a + b , suc degree))
  product = O.bilinear

  left-product : Bilinear (X.original (t + a , n)) (Y.original (b , suc m)) Target
  left-product = postcompose L.bilinear (LinearIso.forward left-coordinate)

  right-product : Bilinear (X.original (a , suc n)) (Y.original (t + b , m)) Target
  right-product = postcompose R.bilinear (LinearIso.forward right-coordinate)

  target-differential = DZ.differential (a + b) degree
  left-differential = DX.differential a n
  right-differential = DY.differential b m

  signs : Signed.Signs
  signs = S.signs

  private
    forward = Z.map target-index
    module σ = Signed.Signs signs
    module H = LeftModuleStr (snd (Z.strict target-index))

    forward-injective : Injective (fst forward)
    forward-injective = isoFunInjective (equivToIso
      (fst (πIso (Restriction.Sections.long-fiber-equivalence B F (M + N)
        (t + (a + b)) s degree) (suc degree))))

    module Reflect = Equation.At forward forward-injective

    left-coordinate-square : (z : fst (Z.original left-index))
      → fst forward (fst (LinearIso.forward left-coordinate) z)
        ≡ fst (LinearIso.forward S.S.left-coordinate) (fst (Z.map left-index) z)
    left-coordinate-square z = Z.Natural.forward-natural left-stage
        (fst (LinearIso.backward (path-iso (cong Z.original left-degree))) z)
      ∙ cong (Z.Coordinate.forward left-stage) (Z.Natural.backward-natural left-degree z)

    right-coordinate-square : (z : fst (Z.original right-index))
      → fst forward (fst (LinearIso.forward right-coordinate) z)
        ≡ fst (LinearIso.forward S.S.right-coordinate) (fst (Z.map right-index) z)
    right-coordinate-square z = Z.Natural.forward-natural right-stage
        (fst (LinearIso.backward (path-iso (cong Z.original right-degree))) z)
      ∙ cong (Z.Coordinate.forward right-stage) (Z.Natural.backward-natural right-degree z)

    target-value : (x : fst (X.original (a , suc n))) (y : fst (Y.original (b , suc m)))
      → fst forward (fst target-differential (Bilinear.value product x y))
        ≡ fst S.target-differential (S.P.Original.product (OC.left-forward x) (OC.right-forward y))
    target-value x y = DZ.square (a + b) degree (Bilinear.value product x y)
      ∙ cong (fst S.target-differential) (OC.product x y)

    left-value : (x : fst (X.original (a , suc n))) (y : fst (Y.original (b , suc m)))
      → fst forward (Bilinear.value left-product (fst left-differential x) y)
        ≡ Bilinear.value S.S.left-product (fst S.left-differential (OC.left-forward x)) (OC.right-forward y)
    left-value x y = left-coordinate-square (Bilinear.value L.bilinear (fst left-differential x) y)
      ∙ cong (fst (LinearIso.forward S.S.left-coordinate)) (LC.product (fst left-differential x) y)
      ∙ cong (λ z → Bilinear.value S.S.left-product z (OC.right-forward y)) (DX.square a n x)

    right-value : (x : fst (X.original (a , suc n))) (y : fst (Y.original (b , suc m)))
      → fst forward (Bilinear.value right-product x (fst right-differential y))
        ≡ Bilinear.value S.S.right-product (OC.left-forward x) (fst S.right-differential (OC.right-forward y))
    right-value x y = right-coordinate-square (Bilinear.value R.bilinear x (fst right-differential y))
      ∙ cong (fst (LinearIso.forward S.S.right-coordinate)) (RC.product x (fst right-differential y))
      ∙ cong (Bilinear.value S.S.right-product (OC.left-forward x)) (DY.square b m y)

  opaque
    leibniz : (x : fst (X.original (a , suc n))) (y : fst (Y.original (b , suc m)))
      → Signed.Equation Target signs
        (fst target-differential (Bilinear.value product x y))
        (Bilinear.value left-product (fst left-differential x) y)
        (Bilinear.value right-product x (fst right-differential y))
    leibniz x y = Reflect.reflect signs _ _ _
      (cong (fst (sign σ.result (Z.strict target-index))) (target-value x y)
       ∙ S.leibniz (OC.left-forward x) (OC.right-forward y)
       ∙ cong₂ H._+_
         (cong (fst (sign σ.left (Z.strict target-index))) (sym (left-value x y)))
         (cong (fst (sign σ.right (Z.strict target-index))) (sym (right-value x y))))
