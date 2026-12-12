{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLayerPairingDegrees where

-- Carry the native a+b, M+N target of the ORIGINAL pairing to the
-- specified adjacent-layer normalization.  Both the basic-connector
-- square and the cover-projection square retain these exact carries.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open import Cubical.Data.Sigma using (_×_)
open PlusBis using (_+'_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionBorelPointedFamilyTransport as Transport
import Hopf.StableRecognitionBorelMappingCupSelected as Cast
import Hopf.StableRecognitionBorelCanonicalAdjacent as Adjacent
import Hopf.StableRecognitionBorelLayerProductFaithfulness as Layers
import Hopf.StableRecognitionBorelMappingLayerConnect as Connect

module At (A : Type) (n j q r : ℕ) where
  private
    a = suc (suc (suc n))
    b = suc (suc (suc j))
    M = Mapping.height a q
    N = Mapping.height b r
    degree = Mapping.height (suc (suc n)) j
    module L = Layers.At A n j q r
    module T = Connect.At A (suc degree) (q +' r)
    module Native = Adjacent.At A M N a (suc (suc j))
    module C = Cast.At A

    Parameter : Type
    Parameter = ℕ × ℕ

    low cochains layer : Parameter → Pointed₀
    low (offset , stage) = Tower.At.space∙ (Mapping.Mapping A offset) stage
    cochains (offset , stage) = Mapping.Mapping A offset
    layer (offset , stage) = fiber∙ (Tower.At.transition∙ (Mapping.Mapping A offset) stage)

    basic : (u : Parameter) → Ω (low u) →∙ layer u
    basic (offset , stage) = Boundary.basic (Tower.At.transition∙ (Mapping.Mapping A offset) stage)

    projection : (u : Parameter) → low u →∙ cochains u
    projection u = fst , refl

    parameters : (M + N , a + b) ≡ (L.target-offset , L.target-stage)
    parameters i = L.offset-add i , L.stage-add i

    cochain-carry : {u v : ℕ} (p : u ≡ v)
      → Transport.carry (cong (Mapping.Mapping A) p) ≡ C.cast p
    cochain-carry {u} = J
      (λ v p → Transport.carry (cong (Mapping.Mapping A) p) ≡ C.cast p)
      (Transport.carry-refl (Mapping.Mapping A u) ∙ sym (C.cast-refl u))

  Left Right Target Lower : Pointed₀
  Left = L.X
  Right = L.Y
  Target = L.Target
  Lower = T.Lower

  low-coordinate : Native.LowerTarget ≃∙ Lower
  low-coordinate = Square.pointed-path-equivalence (cong low parameters)

  layer-coordinate : Native.Target ≃∙ Target
  layer-coordinate = Square.pointed-path-equivalence (cong layer parameters)

  low-map : Native.LowerTarget →∙ Lower
  low-map = ≃∙map low-coordinate

  layer-map : Native.Target →∙ Target
  layer-map = ≃∙map layer-coordinate

  original canonical : Left ⋀∙ Right →∙ Ω Target
  original = Ω→ layer-map ∘∙ Native.original
  canonical = Ω→ layer-map ∘∙ Native.pairing

  comparison : original ≡ canonical
  comparison = cong (Ω→ layer-map ∘∙_) Native.comparison

  left-basic : Ω Native.LowerLeft →∙ Left
  left-basic = Boundary.basic Native.left-arrow

  right-basic : Ω Native.LowerRight →∙ Right
  right-basic = Boundary.basic Native.right-arrow

  basic-square : layer-map ∘∙ Boundary.basic Native.target-arrow ≡ T.connect ∘∙ Ω→ low-map
  basic-square = Transport.natural (λ u → Ω (low u)) layer basic parameters
    ∙ cong (T.connect ∘∙_) (sym (Transport.loop (cong low parameters)))

  loop-basic-square : Ω→ layer-map ∘∙ Ω→ (Boundary.basic Native.target-arrow)
    ≡ Ω→ T.connect ∘∙ Ω→ (Ω→ low-map)
  loop-basic-square = sym (Ω→∘∙ layer-map (Boundary.basic Native.target-arrow))
    ∙ cong Ω→ basic-square ∙ Ω→∘∙ T.connect (Ω→ low-map)

  double-loop : Ω Native.LowerLeft ⋀∙ Ω Native.LowerRight →∙ Ω (Ω Lower)
  double-loop = Ω→ (Ω→ low-map) ∘∙ Native.double-loop

  opaque
    double-connect : original ∘∙ (left-basic ⋀→∙ right-basic)
      ≡ Ω→ T.connect ∘∙ double-loop
    double-connect = ∘∙-assoc (Ω→ layer-map) Native.original (left-basic ⋀→∙ right-basic)
      ∙ cong (Ω→ layer-map ∘∙_) Native.original-double-connect
      ∙ sym (∘∙-assoc (Ω→ layer-map) (Ω→ (Boundary.basic Native.target-arrow)) Native.double-loop)
      ∙ cong (_∘∙ Native.double-loop) loop-basic-square
      ∙ ∘∙-assoc (Ω→ T.connect) (Ω→ (Ω→ low-map)) Native.double-loop

  native-projection : Native.LowerTarget →∙ Mapping.Mapping A (M + N)
  native-projection = projection (M + N , a + b)

  normalized-projection : Lower →∙ Mapping.Mapping A L.target-offset
  normalized-projection = projection (L.target-offset , L.target-stage)

  opaque
    projection-square : C.cast L.offset-add ∘∙ native-projection
      ≡ normalized-projection ∘∙ low-map
    projection-square = cong (_∘∙ native-projection) (sym (cochain-carry L.offset-add))
      ∙ Transport.natural low cochains projection parameters
