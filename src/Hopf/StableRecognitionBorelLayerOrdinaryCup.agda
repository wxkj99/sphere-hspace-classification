{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLayerOrdinaryCup where

-- The ordinary cover product occurring in the ACTUAL relative-layer
-- coefficient computation has exactly the specified fiber cup value.
-- Cover LES inclusions, stage/offset carries, and the integral double-
-- loop index transport are all compared explicitly.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadPairing as Whitehead
import Hopf.StableRecognitionWhiteheadCoefficients as Coefficients
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionWhiteheadLongLESCoordinates as LES
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionBorelMappingLayerConnect as Connect
import Hopf.StableRecognitionBorelLayerProductFaithfulness as Layers
import Hopf.StableRecognitionBorelLayerPairingDegrees as Degrees
import Hopf.StableRecognitionBorelLayerPairingCoefficient as Coefficient
import Hopf.StableRecognitionBorelDoubleLoopProduct as Double
import Hopf.StableRecognitionBorelWhiteheadOrdinaryProduct as Projection
import Hopf.StableRecognitionBorelMappingSmashCup as Native
import Hopf.StableRecognitionBorelMappingCupSelected as Cast
import Hopf.StableRecognitionBorelMappingCoefficientTransport as Transport
import Hopf.StableRecognitionBorelMappingNativeCup as NativeCup

module Lower (A : Type) (n q : ℕ) where
  private
    module C = Coefficients.MappingLayer A (suc n) q
    module L = Connect.At A n q
    module M = Mapping.At A

  projection : L.Lower →∙ Mapping.Mapping A C.M
  projection = fst , refl

  opaque
    formula : (x : fst (πGr (suc (suc n)) L.Lower))
      → Iso.fun (fst L.lower-coefficient) x
        ≡ Iso.fun (fst (M.coefficientGroupIso (suc (suc n)) q))
          (fst (πHom (suc (suc n)) projection) x)
    formula x = cong (Iso.fun (fst (M.coefficientGroupIso (suc (suc n)) q)))
      (LES.inclusion-normalization C.C.unit (suc (suc n)) x)

module At (A : Type) (n j q r : ℕ) where
  private
    a = suc (suc (suc n))
    b = suc (suc (suc j))
    M = Mapping.height a q
    N = Mapping.height b r
    d = Mapping.height (suc (suc n)) j
    t = q +' r
    final-index = suc (suc (suc d))
    final-count = suc final-index
    module D = Degrees.At A n j q r
    module G = Layers.At A n j q r
    module C = Coefficient.At A n j q r
    module W = Whitehead.At A M N a b
    module V = Projection.At A M N a b
    module F = Double.At V.Left V.Right V.Target W.pairing n j
    module P = Integral.At V.Left V.Right V.Target W.pairing (suc n) (suc j)
    module S = Native.At A M N
    module Q = Integral.At S.X S.Y S.Z S.smash (suc n) (suc j)
    module NativeFormula = NativeCup.At A (suc n) (suc j) q r
    module Z = Transport.At A
    module B = Cast.At A
    module MappingA = Mapping.At A
    module L = Connect.At A n q
    module R = Connect.At A j r
    module K = Connect.At A (suc d) t
    module LP = Lower A n q
    module RP = Lower A j r
    module KP = Lower A (suc d) t
    initial-count = suc (suc P.degree)

    native-sum-degree : M + N ≡ Mapping.height initial-count t
    native-sum-degree = sym (+'≡+ M N) ∙ NativeFormula.target-degree

    shift : fst (πGr (suc P.degree) V.Target) → fst (πGr final-index V.Target)
    shift = subst (λ e → fst (πGr (suc e) V.Target)) F.degree-path

    projection-value : (z : fst (πGr final-index V.Target))
      → fst (πHom final-index D.normalized-projection)
          (fst (πHom final-index D.low-map) z)
        ≡ fst (πHom final-index (B.cast G.offset-add))
          (fst (πHom final-index D.native-projection) z)
    projection-value z = sym (Normalization.π-compose final-index
        D.normalized-projection D.low-map z)
      ∙ cong (λ f → fst (πHom final-index f) z) (sym D.projection-square)
      ∙ Normalization.π-compose final-index (B.cast G.offset-add) D.native-projection z

  opaque
    target-value : (z : fst (πGr (suc P.degree) V.Target))
      → C.cover-decoder z
        ≡ Z.value initial-count t (M + N) native-sum-degree
          (fst (πHom (suc P.degree) V.output) z)
    target-value z = KP.formula (fst (πHom final-index D.low-map) (shift z))
      ∙ cong (Iso.fun (fst (MappingA.coefficientGroupIso final-index t)))
          (projection-value (shift z))
      ∙ cong (Z.value final-count t (M + N) G.offset-add)
          (sym (substCommSlice
            (λ e → fst (πGr (suc e) V.Target))
            (λ e → fst (πGr (suc e) (Mapping.Mapping A (M + N))))
            (λ e → fst (πHom (suc e) V.output)) F.degree-path z))
      ∙ Z.index initial-count t (M + N) native-sum-degree
          (cong (λ e → suc (suc e)) F.degree-path) G.offset-add
          (fst (πHom (suc P.degree) V.output) z)

    formula : (x : fst (πGr (suc (suc n)) V.Left))
      (y : fst (πGr (suc (suc j)) V.Right))
      → C.cover-decoder (P.product x y)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = r}
          (Iso.fun (fst L.lower-coefficient) x) (Iso.fun (fst R.lower-coefficient) y)
    formula x y = target-value (P.product x y)
      ∙ cong (Z.value initial-count t (M + N) native-sum-degree)
          (V.InDegree.formula (suc n) (suc j) x y)
      ∙ Z.cast-value initial-count t (M +' N) (M + N) (+'≡+ M N) native-sum-degree
          (Q.product (fst (πHom (suc (suc n)) V.left) x)
            (fst (πHom (suc (suc j)) V.right) y))
      ∙ Z.same-degree initial-count t (M +' N)
          (+'≡+ M N ∙ native-sum-degree) NativeFormula.target-degree
          (Q.product (fst (πHom (suc (suc n)) V.left) x)
            (fst (πHom (suc (suc j)) V.right) y))
      ∙ NativeFormula.product (fst (πHom (suc (suc n)) V.left) x)
          (fst (πHom (suc (suc j)) V.right) y)
      ∙ cong₂ (Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = r})
          (sym (LP.formula x)) (sym (RP.formula y))
