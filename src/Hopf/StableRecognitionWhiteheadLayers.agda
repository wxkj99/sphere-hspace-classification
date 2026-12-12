{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadLayers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _≃∙_)
open import Cubical.Foundations.Equiv.Fiberwise using (fibers-total)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr
import Hopf.BoundedKunnethConnectivity as Connectivity
import Hopf.StableRecognitionWhiteheadTower as Tower

-- This is the literal fiber of the map of sections, not merely an
-- existence statement about a type equivalent to that fiber.
sections-fiberIso : (B : Type) (P Q : B → Type)
  (f : (b : B) → P b → Q b) (q : (b : B) → Q b)
  → Iso (fiber (λ (s : (b : B) → P b) b → f b (s b)) q)
      ((b : B) → fiber (f b) (q b))
Iso.fun (sections-fiberIso B P Q f q) (s , h) b = s b , λ i → h i b
Iso.inv (sections-fiberIso B P Q f q) z = (λ b → fst (z b)) ,
  (λ i b → snd (z b) i)
Iso.sec (sections-fiberIso B P Q f q) z = refl
Iso.ret (sections-fiberIso B P Q f q) z = refl

-- A strictly pointed map has a canonical loop-fiber comparison.  Its
-- two maps just exchange the two interval coordinates of a square.
loop-fiberIso : {A B : Type} (f : A → B) (a : A)
  → Iso (fiber (cong {x = a} {y = a} f) refl)
      (Path (fiber f (f a)) (a , refl) (a , refl))
Iso.fun (loop-fiberIso f a) (p , h) i = p i , λ j → h j i
Iso.inv (loop-fiberIso f a) p = (λ i → fst (p i)) ,
  (λ j i → snd (p i) j)
Iso.sec (loop-fiberIso f a) p = refl
Iso.ret (loop-fiberIso f a) p = refl

module At (Y : Pointed₀) (a : ℕ) where
  module T = Tower.At Y

  High : Type
  High = Tr.∥ typ Y ∥ (suc (suc a))

  Low : Type
  Low = Tr.∥ typ Y ∥ (suc a)

  high-point : High
  high-point = Tr.∣ pt Y ∣ₕ

  low-point : Low
  low-point = Tr.∣ pt Y ∣ₕ

  Layer : Type
  Layer = fiber (T.transition a) (T.point a)

  layer-point : Layer
  layer-point = T.point (suc a) , refl

  Difference : Type
  Difference = fiber (T.lower-trunc a) low-point

  difference-point : Difference
  difference-point = high-point , refl

  LoopDifference : Type
  LoopDifference = difference-point ≡ difference-point

  private
    UpperPath : typ Y → Type
    UpperPath y = Path High (Tr.∣ y ∣ₕ) high-point

    LowerPath : typ Y → Type
    LowerPath y = Path Low (Tr.∣ y ∣ₕ) low-point

    path-map : (y : typ Y) → UpperPath y → LowerPath y
    path-map y = cong (T.lower-trunc a)

    at-point : Iso Layer (fiber (cong {x = high-point} {y = high-point} (T.lower-trunc a)) refl)
    at-point = fibers-total UpperPath LowerPath path-map

    at-point-preserves : Iso.fun at-point layer-point ≡ (refl , refl)
    at-point-preserves = JRefl
      (λ (z : Σ (typ Y) LowerPath) _ → fiber (path-map (fst z)) (snd z))
      (refl , refl)

  coordinateIso : Iso Layer LoopDifference
  coordinateIso = compIso at-point (loop-fiberIso (T.lower-trunc a) high-point)

  coordinate-point : Iso.fun coordinateIso layer-point ≡ refl
  coordinate-point = cong (Iso.fun (loop-fiberIso (T.lower-trunc a) high-point))
    at-point-preserves

  coordinate : (Layer , layer-point) ≃∙ (LoopDifference , refl)
  coordinate = isoToEquiv coordinateIso , coordinate-point

  -- Connectivity of the lower truncation map follows from the actual
  -- triangle of truncation units and connected cancellation.
  lower-connected : isConnectedFun (suc a) (T.lower-trunc a)
  lower-connected = isConnectedFunCancel
    (Tr.∣_∣ₕ {A = typ Y} {n = suc (suc a)}) (T.lower-trunc a) a
    (isConnectedFunSubtr a 2 Tr.∣_∣ₕ
      (Connectivity.Cover.unit-connected (suc (suc a)) Y))
    (Connectivity.Cover.unit-connected (suc a) Y)

  difference-connected : isConnected (suc a) Difference
  difference-connected = lower-connected low-point

  difference-truncated : isOfHLevel (suc (suc a)) Difference
  difference-truncated = isOfHLevelΣ (suc (suc a))
    (Tr.isOfHLevelTrunc (suc (suc a))) λ z →
      isOfHLevelPath (suc (suc a))
        (isOfHLevelSuc (suc a) (Tr.isOfHLevelTrunc (suc a))) _ _

  layer-connected : isConnected a Layer
  layer-connected = isConnectedRetractFromIso a coordinateIso
    (isConnectedPath a difference-connected difference-point difference-point)

  layer-truncated : isOfHLevel (suc a) Layer
  layer-truncated = isOfHLevelRetractFromIso (suc a) coordinateIso
    (isOfHLevelPath' (suc a) difference-truncated difference-point difference-point)

-- Apply the general fiber-of-sections equivalence to the actual tower.
module Sections (B : Type) (F : B → Type) (M a : ℕ) where
  module T = Tower.Sections B F M

  Layer : Type
  Layer = fiber (T.transition a) (T.point a)

  layer-point : Layer
  layer-point = T.point (suc a) , refl

  Pointwise : Type
  Pointwise = (b : B) → At.Layer (T.mapping b) a

  pointwiseIso : Iso Layer Pointwise
  pointwiseIso = sections-fiberIso B
    (λ b → Tower.At.Space (T.mapping b) (suc a))
    (λ b → Tower.At.Space (T.mapping b) a)
    (λ b → Tower.At.transition (T.mapping b) a)
    (T.point a)

  pointwise-point : Iso.fun pointwiseIso layer-point
    ≡ (λ b → At.layer-point (T.mapping b) a)
  pointwise-point = refl

  Loops : Type
  Loops = (b : B) → At.LoopDifference (T.mapping b) a

  private
    pointwise-loops : Iso Pointwise Loops
    Iso.fun pointwise-loops z b = Iso.fun (At.coordinateIso (T.mapping b) a) (z b)
    Iso.inv pointwise-loops z b = Iso.inv (At.coordinateIso (T.mapping b) a) (z b)
    Iso.sec pointwise-loops z i b = Iso.sec (At.coordinateIso (T.mapping b) a) (z b) i
    Iso.ret pointwise-loops z i b = Iso.ret (At.coordinateIso (T.mapping b) a) (z b) i

  coordinateIso : Iso Layer Loops
  coordinateIso = compIso pointwiseIso pointwise-loops

  coordinate-point : Iso.fun coordinateIso layer-point ≡ (λ _ → refl)
  coordinate-point i b = At.coordinate-point (T.mapping b) a i

  layer-truncated : isOfHLevel (suc a) Layer
  layer-truncated = isOfHLevelRetractFromIso (suc a) pointwiseIso
    (isOfHLevelΠ (suc a) (λ b → At.layer-truncated (T.mapping b) a))
