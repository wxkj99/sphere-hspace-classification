{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWordPageMaps where

-- The Sq-word transgression uses this actual map of path fibrations
-- and its actual maps on every derived page.  No cocycle is selected
-- from a truncated class, and the based-fiber transport is retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ; pt)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Module using (LeftModuleHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM+1→EM)
import Cubical.HITs.SetTruncation as ST
open import LW.CohBase using (H; pullH)
open import Hopf.StableRecognition using (K; ι; generator)
open import Hopf.StableRecognitionIndices using (Gen; gdegree)
import Hopf.StableRecognitionPointedWords as Words
import Hopf.StableRecognitionTransgressionPower as Powers
import Hopf.StableRecognitionStep as Step
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionDerivedTowerMap as Maps
import Hopf.StableRecognitionIndexedCoupleMap as IndexedMap

module At (n : ℕ) (positive : 0 < n) (s : ℕ) (x : Gen n) where
  module W = Words.Successor n positive
  module Power = Powers.Successor n positive
  module D = Powers.Powers (K n)
  module C = Step.Comparison n

  degree : ℕ
  degree = W.fibre-degree s x

  module P = Path.Map (W.theta s x)

  actual-fiber-map : K n → K degree
  actual-fiber-map z = ΩEM+1→EM {G = ℤ/2} degree (P.fiber-coordinate (C.enc z))

  fiber-map-is-word : (z : K n) → actual-fiber-map z ≡ W.fibre-map s x z
  fiber-map-is-word z = cong (ΩEM+1→EM {G = ℤ/2} degree)
    (P.fiber-is-loop (C.enc z))

  actual-fiber-class : pullH degree actual-fiber-map (ι degree)
    ≡ D.dyadic s (gdegree x) (generator x)
  actual-fiber-class = cong (λ f → pullH degree f (ι degree))
      (funExt fiber-map-is-word) ∙ W.fibre-class s x

  actual-base-class : pullH (suc degree) (fst (W.theta s x)) (ι (suc degree))
    ≡ Power.higher-class s x
  actual-base-class = W.theta-class s x

  -- The total space on each side is the actual singleton path space.
  source-total-contractible : isContr P.S.Total
  source-total-contractible = P.S.total-contractible

  target-total-contractible : isContr P.T.Total
  target-total-contractible = P.T.total-contractible

  module Pages (M : ℕ) where
    module Comparison = Maps.FamilyMap
      (K (suc degree)) (K (suc n)) P.T.Fiber P.S.Fiber
      (fst (W.theta s x)) P.on-fiber M

    page-map : (r : ℕ) → IndexedMap.IndexedMap
      (Comparison.S.page r) (Comparison.T.page r)
    page-map = Comparison.page-map

    E-map : (r a k : ℕ) → LeftModuleHom (Comparison.S.E r a k) (Comparison.T.E r a k)
    E-map = Comparison.E-map

    -- Each successor map is literally the induced map on the native
    -- cycle/image quotient, not just an abstract isomorphic map.
    next-page-map : (r a k : ℕ)
      → E-map (suc r) a k ≡ IndexedMap.OnMap.E'-map (page-map r) a k
    next-page-map r a k = refl
