{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialTargetCoordinates where

-- The original page-zero product stage/degree transport and the two
-- whole section-layer transports have the SAME ordinary coordinate.
-- Every statement is for arbitrary homotopy classes, not only pure
-- insertions.  Only the numerical index space is a set.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module using (LeftModule)
open import Cubical.Homotopy.Group.Base using (πHom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadLES as LES
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionDerivedPairingCoordinates as Pair
import Hopf.StableRecognitionOffsetFirstPageCoordinates as Ordinary
import Hopf.StableRecognitionFirstPageOrdinary as First
import Hopf.StableRecognitionHomotopyCoordinates as Homotopy
import Hopf.StableRecognitionSetLinearCoordinates as Move
import Hopf.StableRecognitionBorelPointedFamilyTransport as Carry
import Hopf.StableRecognitionBorelIndexedOrdinaryCoordinates as Compare

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (n j p s q r : ℕ) where
  private
    module L = Ordinary.At B F connected p q
    module R = Ordinary.At B F connected s r

  a b M N degree t v old : ℕ
  a = suc (suc (suc (n + p)))
  b = suc (suc (suc (j + s)))
  M = Mapping.height a q
  N = Mapping.height b r
  degree = suc (Mapping.height (suc (suc n)) j)
  t = p +' s
  v = q +' r
  old = suc (Mapping.height (suc (suc (n + p))) (j + s))

  private
    module O = Ordinary.At B F connected t v
    module Z = First.At B F connected degree t v
    original = Pair.product-coordinates (snd (L.canonical n)) (snd (R.canonical j))

  output : Coordinates (M + N) zero t v
  output .Coordinates.a = a + b + zero
  output .Coordinates.k = n + j + zero + 3
  output .Coordinates.stage = cong (((a + b + zero) + zero) +_) (+'≡+ q r)
    ∙ Coordinates.stage original
  output .Coordinates.degree = cong ((n + j + zero + 3 + zero) +_)
      (cong (_+ 3) (cong₂ _+_ (+'≡+ p s) (+'≡+ q r)))
    ∙ Coordinates.degree original

  Parameter : Type
  Parameter = ℕ × ℕ

  Index : Type
  Index = Parameter × ℕ

  layer : Parameter → Pointed₀
  layer (height , stage) = LES.Sections.layer (typ B) F height stage

  cell : Index → LeftModule Integral.ℤRing ℓ-zero
  cell ((height , stage) , loops) = Pages.Sections.E (typ B) F height zero stage loops

  unpack : O.Index → Index
  unpack (height , coordinate) = (height , Coordinates.a coordinate) , Coordinates.k coordinate

  raw-index : Index
  raw-index = (M + N , a + b) , degree

  to-page : raw-index ≡ unpack (M + N , output)
  to-page i = (M + N , Indices.product-stage zero a b i) , Indices.product-degree zero n j i

  target-coordinate : LinearIso (cell raw-index) (cell (unpack (M + N , output)))
  target-coordinate = path-iso (cong cell to-page)

  native-ordinary : fst (cell (unpack (M + N , output))) → fst O.TargetGroup
  native-ordinary = Iso.fun (fst (O.ordinary (M + N , output)))

  normal-ordinary : fst (cell (unpack (O.canonical degree))) → fst O.TargetGroup
  normal-ordinary = Iso.fun (fst Z.actual-first-page)

  module WithPaths
    (first : Path Parameter (M + N , a + b)
      (Mapping.height (3 + old) v , 3 + old))
    (second : old ≡ degree + t) where
    private
      set-index = isSet× (isSet× isSetℕ isSetℕ) isSetℕ
      module C = Move.On {R = Integral.ℤRing} set-index cell
      module Q = Compare.At {R = Integral.ℤRing} set-index cell O.Index unpack
        (fst O.TargetGroup) (λ i → Iso.fun (fst (O.ordinary i)))

      to-middle : raw-index ≡ ((Mapping.height (3 + old) v , 3 + old) , degree)
      to-middle i = first i , degree

      to-normal : ((Mapping.height (3 + old) v , 3 + old) , degree)
        ≡ unpack (O.canonical degree)
      to-normal i = (Mapping.height (3 + second i) v , 3 + second i) , degree

      entire : raw-index ≡ unpack (O.canonical degree)
      entire = to-middle ∙ to-normal

      normal-to-native : O.canonical degree ≡ (M + N , output)
      normal-to-native = cong O.canonical (Indices.product-degree zero n j)
        ∙ O.canonical-path (M + N , output)

    first-map : layer (M + N , a + b) →∙ layer (Mapping.height (3 + old) v , 3 + old)
    first-map = Carry.carry (cong layer first)

    second-map : layer (Mapping.height (3 + old) v , 3 + old)
      →∙ layer (Mapping.height (3 + (degree + t)) v , 3 + (degree + t))
    second-map = Carry.carry
      (cong (λ h → layer (Mapping.height (3 + h) v , 3 + h)) second)

    opaque
      combined : (z : fst (cell raw-index))
        → fst (πHom (suc degree) second-map) (fst (πHom (suc degree) first-map) z)
          ≡ C.forward entire z
      combined z = cong (fst (πHom (suc degree) second-map))
          (Homotopy.π-carry degree (cong layer first) z)
        ∙ Homotopy.π-carry degree
          (cong (λ h → layer (Mapping.height (3 + h) v , 3 + h)) second)
          (C.forward to-middle z)
        ∙ C.composite to-middle to-normal entire z

      value : (z : fst (cell raw-index))
        → native-ordinary (fst (LinearIso.forward target-coordinate) z)
          ≡ normal-ordinary
            (fst (πHom (suc degree) second-map) (fst (πHom (suc degree) first-map) z))
      value z = Q.compare to-page entire (sym normal-to-native) z
        ∙ cong (λ e → Iso.fun (fst e) (C.forward entire z)) (O.canonical-coordinate degree)
        ∙ cong normal-ordinary (sym (combined z))
