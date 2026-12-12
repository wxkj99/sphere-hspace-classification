{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadRowChoices where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumRight; suc-≤-suc; ≤-+ˡ; ≤-sucℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
import Cubical.HITs.Truncation as Tr
import Hopf.BoundedKunnethConnectivity as Mapping
import Hopf.BoundedKunnethHomotopyGroups as Bounds
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLongLifting as Long
import Hopf.StableRecognitionWhiteheadLongLayers as Layers
import Hopf.StableRecognitionSmashConnectivity as Smash
import Hopf.StableRecognitionWhiteheadRelativeBounds as Relative
import Hopf.StableRecognitionHomotopyPointChoices as Choices

module LayerBounds (Y : Pointed₀) (a t : ℕ) where
  module W = Tower.At Y
  module L = Layers.At Y a t

  difference-truncated : isOfHLevel (suc (t + a)) L.Difference
  difference-truncated = isOfHLevelΣ (suc (t + a))
    (Tr.isOfHLevelTrunc (suc (t + a))) λ z →
      isOfHLevelPlus (suc t)
        (isOfHLevelPath' a (Tr.isOfHLevelTrunc (suc a)) _ _)

  truncated : isOfHLevel (t + a) (typ L.Layer)
  truncated = isOfHLevelRetractFromIso (t + a) L.coordinateIso
    (isOfHLevelPath' (t + a) difference-truncated L.difference-point L.difference-point)

  connected : isConnected a (typ L.Layer)
  connected = Relative.fiber-connected a (fst L.long-map)
    (isConnectedSubtr a (suc t) (W.connected (t + a)))
    (W.connected a) _

-- This is the mapping space of ROW FIBERS, not the mapping space of
-- the two input layers' smash into the loop of a long output layer.
-- The latter need not be a Set for long relative length.
module LongRows (Y₁ Y₂ Y₃ : Pointed₀) (a b u : ℕ) where
  t c : ℕ
  t = suc u
  c = a + b
  module W = Tower.At Y₁
  module V = Tower.At Y₂
  module Down = Long.At Y₂ Y₂
  module Target = LayerBounds Y₃ c t

  Upper Lower : Pointed₀
  Upper = W.space∙ (t + a) ⋀∙ V.space∙ (t + b)
  Lower = W.space∙ (t + a) ⋀∙ V.space∙ b

  arrow : Upper →∙ Lower
  arrow = idfun (typ (W.space∙ (t + a))) ⋀∙→refl fst (Down.strict-down b t)

  row : Pointed₀
  row = fiber∙ arrow

  lower-connected : isConnected (suc (t + c)) (typ Lower)
  lower-connected = subst (λ n → isConnected (suc n) (typ Lower))
    (sym (+-assoc t a b))
    (Smash.smash-connected (t + a) b _ _ (W.connected (t + a)) (V.connected b))

  private
    high-bound : t + c ≤ (t + a) + (t + b)
    high-bound = subst (_≤ (t + a) + (t + b)) (sym (+-assoc t a b))
      (≤-+ˡ {k = t + a} (≤SumRight {n = b} {k = t}))

  upper-connected : isConnected (suc (t + c)) (typ Upper)
  upper-connected = Bounds.weaken (suc-≤-suc high-bound)
    (Smash.smash-connected (t + a) (t + b) _ _
      (W.connected (t + a)) (V.connected (t + b)))

  row-connected : isConnected (t + c) (typ row)
  row-connected = Relative.fiber-connected (t + c) (fst arrow)
    (Bounds.weaken ≤-sucℕ upper-connected) lower-connected _

  row-maps-prop : isProp (row →∙ Target.L.Layer)
  row-maps-prop = Mapping.pointed-maps-truncated 1 (u + c)
    row Target.L.Layer row-connected Target.truncated

  row-paths-unique : (f g : row →∙ Target.L.Layer) (p q : f ≡ g) → p ≡ q
  row-paths-unique = isProp→isSet row-maps-prop

-- A normalized ordinary homotopy supplies one missing basepoint face.
-- Eliminate that SINGLE mere face only in a proposition-valued goal.
-- Set-truncation of the based mapping type then identifies the chosen
-- pointed row path with that supplied, normalized homotopy.  This does
-- not select a family of fillers indexed by points of the source.
normalize-chosen-path : {A B : Pointed₀}
  → isConnected 3 (typ B) → isSet (A →∙ B)
  → (f g : A →∙ B) (chosen : f ≡ g) (h : fst f ≡ fst g)
  → {R : Type} → isProp R
  → ((face : PathP (λ i → h i (pt A) ≡ pt B) (snd f) (snd g))
      → chosen ≡ ΣPathP (h , face) → R)
  → R
normalize-chosen-path {A} {B} connected maps-set f g chosen h prop use =
  Tr.rec prop (λ p → use (toPathP p) (maps-set f g chosen (ΣPathP (h , toPathP p))))
    (Choices.point-paths-mere-equal connected
      (subst (λ k → k (pt A) ≡ pt B) h (snd f)) (snd g))
