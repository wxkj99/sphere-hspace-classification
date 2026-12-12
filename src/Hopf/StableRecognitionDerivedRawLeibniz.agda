{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedRawLeibniz where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear using (Bilinear; sign)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (source-stage; homotopy-index; triangle)
open import Hopf.StableRecognitionIndexedBoundaryPathCoherence using (degree-successor)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedProductCoordinates as Family
import Hopf.StableRecognitionDerivedLongRelativeProducts as Products
import Hopf.StableRecognitionDerivedLongRelativeDifferential as Differential
import Hopf.StableRecognitionDerivedOriginalProductTransport as ProductTransport
import Hopf.StableRecognitionDerivedRawDifferentialTransport as DifferentialTransport
import Hopf.StableRecognitionWhiteheadLongLeibniz as Geometry
import Hopf.StableRecognitionSetLinearCoordinates as Coordinates
import Hopf.StableRecognitionCharacteristicTwoWindowTransfer as Signed
import Hopf.StableRecognitionSignedEquationCoordinates as Equation

-- A single ACTUAL integral raw identity, at arbitrary specified native
-- product coordinates.  The three instances below the interface give
-- the native cc, uc and cu laws.  Positive stages and the geometric
-- range are explicit; no assertion at every Nat stage is made.
module At (B : Type) (F : B → Type) (M N s a b k l c d : ℕ)
  (center-stage : a + b + triangle s ≡ c)
  (center-degree : suc k + suc l + s + 3 ≡ suc d)
  (left-stage : (suc s + a) + b + triangle s ≡ suc s + c)
  (left-degree : k + suc l + s + 3 ≡ d)
  (right-stage : a + (suc s + b) + triangle s ≡ suc s + c)
  (right-degree : suc k + l + s + 3 ≡ d)
  (w v : ℕ)
  (left-positive : suc w ≡ source-stage s a)
  (right-positive : suc v ≡ source-stage s b)
  (range : 3 ≤ suc w + suc v) where

  private
    n = homotopy-index s k
    m = homotopy-index s l
    module X = Family.Family B F M s
    module Y = Family.Family B F N s
    module Z = Family.Family B F (M + N) s
    module CX = Coordinates.On (isSet× isSetℕ isSetℕ) X.original
    module CY = Coordinates.On (isSet× isSetℕ isSetℕ) Y.original
    module CZ = Coordinates.On (isSet× isSetℕ isSetℕ) Z.original
    module P = Products.Sections B F M N s
    module G = Geometry.At B F M N w v s range n m
    module Dₓ = Differential.Sections.Differential B F M s a k
    module Dᵧ = Differential.Sections.Differential B F N s b l
    module D = Differential.Sections.Differential B F (M + N) s c d

    input-left : Path Family.Index
      (source-stage s a , homotopy-index s (suc k)) (suc w , suc n)
    input-left i = left-positive (~ i) , degree-successor s k i

    input-right : Path Family.Index
      (source-stage s b , homotopy-index s (suc l)) (suc v , suc m)
    input-right i = right-positive (~ i) , degree-successor s l i

    module DL = DifferentialTransport.At.Into B F M s a k (suc w) n input-left
    module DR = DifferentialTransport.At.Into B F N s b l (suc v) m input-right
    module CP₀ = ProductTransport.At B F M N s a b (suc k) (suc l)
      c (suc d) center-stage center-degree
    module CP = CP₀.Into (suc w , suc n) (suc v , suc m) input-left input-right
    module DT = DifferentialTransport.At.Into B F (M + N) s c d
      (suc w + suc v) G.degree CP.output
    module LP₀ = ProductTransport.At B F M N s (suc s + a) b k (suc l)
      (suc s + c) d left-stage left-degree
    module LP = LP₀.Into (suc s + suc w , n) (suc v , suc m) DL.output input-right
    module RP₀ = ProductTransport.At B F M N s a (suc s + b) (suc k) l
      (suc s + c) d right-stage right-degree
    module RP = RP₀.Into (suc w , suc n) (suc s + suc v , m) input-left DR.output

  SourceLeft SourceRight Target : LeftModule Integral.ℤRing ℓ-zero
  SourceLeft = P.raw-module M a (suc k)
  SourceRight = P.raw-module N b (suc l)
  Target = P.raw-module (M + N) (suc s + c) d

  center-product = CP₀.raw-product
  left-product = LP₀.raw-product
  right-product = RP₀.raw-product
  target-differential = D.map
  left-differential = Dₓ.map
  right-differential = Dᵧ.map

  signs : Signed.Signs
  signs = G.signs

  private
    target-coordinate : LinearIso Target G.Target
    target-coordinate = path-iso (cong Z.original DT.output)

    module Reflect = Equation.At (LinearIso.forward target-coordinate)
      (λ x y p → sym (LinearIso.retract target-coordinate x)
        ∙ cong (fst (LinearIso.backward target-coordinate)) p
        ∙ LinearIso.retract target-coordinate y)
    module σ = Signed.Signs signs
    module T = LeftModuleStr (snd G.Target)

    left-path : Path Family.Index G.left-index G.target-index
    left-path = sym G.left-degree ∙ G.left-stage

    right-path : Path Family.Index G.right-index G.target-index
    right-path = sym G.right-degree ∙ G.right-stage

    left-coordinate-value : (z : fst (Z.original G.left-index))
      → fst (LinearIso.forward G.left-coordinate) z ≡ CZ.forward left-path z
    left-coordinate-value z = cong (CZ.forward G.left-stage)
        (CZ.backward-forward G.left-degree z)
      ∙ CZ.composite (sym G.left-degree) G.left-stage left-path z

    right-coordinate-value : (z : fst (Z.original G.right-index))
      → fst (LinearIso.forward G.right-coordinate) z ≡ CZ.forward right-path z
    right-coordinate-value z = cong (CZ.forward G.right-stage)
        (CZ.backward-forward G.right-degree z)
      ∙ CZ.composite (sym G.right-degree) G.right-stage right-path z

    target-value : (x : fst SourceLeft) (y : fst SourceRight)
      → CZ.forward DT.output (fst target-differential (Bilinear.value center-product x y))
        ≡ fst G.target-differential
            (Bilinear.value G.product (CX.forward input-left x) (CY.forward input-right y))
    target-value x y = DT.value DT.output (Bilinear.value center-product x y)
      ∙ cong (fst G.target-differential) (CP.value CP.output x y)

    left-value : (x : fst SourceLeft) (y : fst SourceRight)
      → CZ.forward DT.output (Bilinear.value left-product (fst left-differential x) y)
        ≡ Bilinear.value G.left-product
          (fst G.left-differential (CX.forward input-left x)) (CY.forward input-right y)
    left-value x y = sym (CZ.composite LP.output left-path DT.output
        (Bilinear.value left-product (fst left-differential x) y))
      ∙ cong (CZ.forward left-path) (LP.value LP.output (fst left-differential x) y)
      ∙ sym (left-coordinate-value _)
      ∙ cong (λ z → Bilinear.value G.left-product z (CY.forward input-right y))
          (DL.value DL.output x)

    right-value : (x : fst SourceLeft) (y : fst SourceRight)
      → CZ.forward DT.output (Bilinear.value right-product x (fst right-differential y))
        ≡ Bilinear.value G.right-product
          (CX.forward input-left x) (fst G.right-differential (CY.forward input-right y))
    right-value x y = sym (CZ.composite RP.output right-path DT.output
        (Bilinear.value right-product x (fst right-differential y)))
      ∙ cong (CZ.forward right-path) (RP.value RP.output x (fst right-differential y))
      ∙ sym (right-coordinate-value _)
      ∙ cong (Bilinear.value G.right-product (CX.forward input-left x))
          (DR.value DR.output y)

  opaque
    leibniz : (x : fst SourceLeft) (y : fst SourceRight)
      → Signed.Equation Target signs
          (fst target-differential (Bilinear.value center-product x y))
          (Bilinear.value left-product (fst left-differential x) y)
          (Bilinear.value right-product x (fst right-differential y))
    leibniz x y = Reflect.reflect signs _ _ _
      (cong (fst (sign σ.result G.Target)) (target-value x y)
        ∙ G.leibniz (CX.forward input-left x) (CY.forward input-right y)
        ∙ cong₂ T._+_
          (cong (fst (sign σ.left G.Target)) (sym (left-value x y)))
          (cong (fst (sign σ.right G.Target)) (sym (right-value x y))))
