{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialProductCoordinates where

-- The SAME P0 multiplication is the original whole-section pairing in
-- ordinary coordinates.  No pure-element or spanning assumption occurs.
-- Both actual target carries are retained, and the source middle maps
-- are removed only by DerivedInitialPairingInputs' computation proofs.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Homotopy.Group.Base using (πHom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionDerivedInitialProduct as Initial
import Hopf.StableRecognitionDerivedInitialPairingInputs as Inputs
import Hopf.StableRecognitionDerivedInitialPairingCoordinates as Coordinates
import Hopf.StableRecognitionWhiteheadAdjacentCanonicalPairing as Adjacent
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionBorelActualSectionCup as Actual
import Hopf.StableRecognitionBorelAdjacentSectionComparison as Comparison
import Hopf.StableRecognitionBorelInitialTargetCoordinates as Target
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionSmashPairingPostNaturality as Natural

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (n j p s q r : ℕ) where
  private
    module T = Target.At B F connected n j p s q r
    w = 2 + (n + p)
    v = 2 + (j + s)
    module P = Initial.At (typ B) F T.M T.N T.a T.b n j w v refl refl
    module I = Inputs.At (typ B) F T.M T.N T.a T.b n j w v refl refl
    module C = Coordinates.At (typ B) F T.M T.N T.a T.b n j w v refl refl
    module A = Adjacent.At (typ B) F T.M T.N w v zero n j
    module X = Sections.FirstPage (typ B) F n p q
    module Y = Sections.FirstPage (typ B) F j s r
    module Z = Sections.Family (typ B) F T.old T.v
    module G = Comparison.At (typ B) F (n + p) (j + s) q r n j
    original = Actual.At.original (typ B) F (n + p) (j + s) q r
    module R = Relative.At X.L.ActualLayer Y.L.ActualLayer Z.ActualLayer original n j
    module N = Natural.RelativeAt X.L.ActualLayer Y.L.ActualLayer
      A.Z.R.R.Actual.F.target-fiber Z.ActualLayer A.short-pairing G.target-layer-map n j

  initial-product = P.product
  native-ordinary = T.native-ordinary
  normal-ordinary = T.normal-ordinary
  output = T.output

  module WithPath (second : T.old ≡ T.degree + T.t) where
    private
      module K = T.WithPaths G.target-parameters second

    normalized-product : fst (Pages.Sections.E (typ B) F T.M zero T.a n)
      → fst (Pages.Sections.E (typ B) F T.N zero T.b j)
      → fst (Pages.Sections.E (typ B) F
          (Mapping.height (3 + (T.degree + T.t)) T.v)
          zero (3 + (T.degree + T.t)) T.degree)
    normalized-product x y = fst (πHom (suc T.degree) K.second-map) (R.product x y)

    opaque
      value : (x : fst (Pages.Sections.E (typ B) F T.M zero T.a n))
        (y : fst (Pages.Sections.E (typ B) F T.N zero T.b j))
        → native-ordinary (Bilinear.value initial-product x y)
          ≡ normal-ordinary (normalized-product x y)
      value x y = cong native-ordinary (I.value x y)
        ∙ cong (λ z → native-ordinary (fst (LinearIso.forward T.target-coordinate) z))
          (cong (λ μ → Bilinear.value μ x y) (sym C.adjacent-shape))
        ∙ K.value (A.Short.product x y)
        ∙ cong (λ z → normal-ordinary (fst (πHom (suc T.degree) K.second-map) z))
          (sym (N.product x y)
           ∙ cong (λ μ → Relative.At.product X.L.ActualLayer Y.L.ActualLayer
               Z.ActualLayer μ n j x y) G.comparison)
