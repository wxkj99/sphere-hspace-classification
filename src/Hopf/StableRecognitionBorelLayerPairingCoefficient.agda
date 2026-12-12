{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLayerPairingCoefficient where

-- Compute the ORIGINAL normalized adjacent relative pairing on both
-- actual basic inputs.  The double-loop sign is removed only after
-- the actual exponent-two cohomology coefficient homomorphism.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; GrIso-πΩ-π)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadPairing as Whitehead
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionPiLoopNaturality as PiNatural
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativePairingNaturality as Natural
import Hopf.StableRecognitionSmashLoopSecond as Second
import Hopf.StableRecognitionLESBasicSign as Sign
import Hopf.StableRecognitionLoopSignHomotopy as Signs
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCupScalarNaturality as Field
import Hopf.StableRecognitionBorelLayerPairingDegrees as Degrees
import Hopf.StableRecognitionBorelCanonicalAdjacent as Adjacent
import Hopf.StableRecognitionBorelDoubleLoopProduct as Double
import Hopf.StableRecognitionBorelMappingLayerConnect as Connect
import Hopf.StableRecognitionBorelMappingLayerLoop as Loop

module At (A : Type) (n j q r : ℕ) where
  private
    a = suc (suc (suc n))
    b = suc (suc (suc j))
    M = Mapping.height a q
    N = Mapping.height b r
    d = Mapping.height (suc (suc n)) j
    negative = Second.odd a
    module D = Degrees.At A n j q r
    module W = Whitehead.At A M N a b
    module Adj = Adjacent.At A M N a (suc (suc j))
    module P = Integral.At D.Left D.Right (Ω D.Target) D.original n j
    module F = Double.At Adj.LowerLeft Adj.LowerRight Adj.LowerTarget W.pairing n j
    module K = Connect.At A (suc d) (q +' r)
    module T = Loop.At A d (q +' r)
    module L = Connect.At A n q
    module R = Connect.At A j r
    C = Cohomology.coHomGr (q +' r) ℤ/2 A
    module C₂ = Two.At ℤ/2 Field.field-double
    module E₂ = Two.At C (C₂.cohomology-double A (q +' r))

    connector : Ω Adj.LowerTarget →∙ D.Target
    connector = K.connect ∘∙ Ω→ D.low-map

    connector-square : Ω→ connector ∘∙ F.pairing
      ≡ D.original ∘∙ (D.left-basic ⋀→∙ D.right-basic)
    connector-square = cong (_∘∙ F.pairing) (Ω→∘∙ K.connect (Ω→ D.low-map))
      ∙ ∘∙-assoc (Ω→ K.connect) (Ω→ (Ω→ D.low-map)) F.pairing
      ∙ sym D.double-connect

    module Square = Natural.At (Ω Adj.LowerLeft) (Ω Adj.LowerRight) (Ω Adj.LowerTarget)
      D.Left D.Right D.Target D.left-basic D.right-basic connector
      F.pairing D.original connector-square n j

    image : GroupHom (πGr (suc (suc (suc d))) Adj.LowerTarget) (AbGroup→Group C)
    image = compGroupHom (πHom (suc (suc (suc d))) D.low-map)
      (GroupIso→GroupHom K.lower-coefficient)

    image-sign : (negative : Bool)
      (z : fst (πGr (suc (suc (suc d))) Adj.LowerTarget))
      → fst image (Sign.sign negative (πGr (suc (suc (suc d))) Adj.LowerTarget) z)
        ≡ fst image z
    image-sign false z = refl
    image-sign true z = Signs.homomorphic true image z ∙ E₂.inverse-fixed (fst image z)

  product : fst (πGr (suc n) D.Left) → fst (πGr (suc j) D.Right)
    → fst (πGr (suc d) (Ω D.Target))
  product = P.product

  cover-decoder : fst (πGr (suc F.ordinary-degree) Adj.LowerTarget) → fst C
  cover-decoder z = fst image
    (subst (λ e → fst (πGr (suc e) Adj.LowerTarget)) F.degree-path z)

  ordinary : fst (πGr (suc n) (Ω Adj.LowerLeft))
    → fst (πGr (suc j) (Ω Adj.LowerRight))
    → fst (πGr (suc F.ordinary-degree) Adj.LowerTarget)
  ordinary = F.ordinary

  opaque
    on-basic : (x : fst (πGr (suc n) (Ω Adj.LowerLeft)))
      (y : fst (πGr (suc j) (Ω Adj.LowerRight)))
      → Iso.fun (fst T.coefficient)
          (product (fst (πHom (suc n) D.left-basic) x)
            (fst (πHom (suc j) D.right-basic) y))
        ≡ cover-decoder (ordinary x y)
    on-basic x y = T.formula
        (product (fst (πHom (suc n) D.left-basic) x)
          (fst (πHom (suc j) D.right-basic) y))
      ∙ cong (Iso.fun (fst K.coefficient)) (sym (Square.product x y))
      ∙ cong (Iso.fun (fst K.coefficient))
          (Normalization.π-compose (suc (suc d)) K.connect (Ω→ D.low-map) (Square.P.product x y))
      ∙ K.formula (fst (πHom (suc (suc d)) (Ω→ D.low-map)) (Square.P.product x y))
      ∙ cong (Iso.fun (fst K.lower-coefficient))
          (PiNatural.one (suc (suc d)) D.low-map (Square.P.product x y))
      ∙ cong (fst image) (F.formula x y)
      ∙ cong (fst image) (substCommSlice
          (λ e → fst (πGr (suc e) Adj.LowerTarget))
          (λ e → fst (πGr (suc e) Adj.LowerTarget))
          (λ e → Sign.sign negative (πGr (suc e) Adj.LowerTarget))
          F.degree-path (ordinary x y))
      ∙ image-sign negative
          (subst (λ e → fst (πGr (suc e) Adj.LowerTarget)) F.degree-path (ordinary x y))

  left-lift : fst (πGr (suc n) D.Left) → fst (πGr (suc n) (Ω Adj.LowerLeft))
  left-lift = Iso.inv (fst L.connect-isomorphism)

  right-lift : fst (πGr (suc j) D.Right) → fst (πGr (suc j) (Ω Adj.LowerRight))
  right-lift = Iso.inv (fst R.connect-isomorphism)

  opaque
    all-inputs : (x : fst (πGr (suc n) D.Left)) (y : fst (πGr (suc j) D.Right))
      → Iso.fun (fst T.coefficient) (product x y)
        ≡ cover-decoder (ordinary (left-lift x) (right-lift y))
    all-inputs x y = cong (Iso.fun (fst T.coefficient))
        (sym (cong₂ product (Iso.sec (fst L.connect-isomorphism) x)
          (Iso.sec (fst R.connect-isomorphism) y)))
      ∙ on-basic (left-lift x) (right-lift y)
