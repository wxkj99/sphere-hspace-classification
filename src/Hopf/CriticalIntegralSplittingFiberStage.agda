{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralSplittingFiberStage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.SetTruncation as ST
open import LW.CohBase using (H)
import Hopf.CriticalIntegralSplitting as Split
import Hopf.CriticalIntegralSplittingFiberEncoding as Encoding

opaque
  pull : (null : Split.LoopNull) (W : Type) (q : W → typ (Ω Split.Y))
    → Path (H 4 W)
      ST.∣ (λ w → snd (Iso.fun (Split.second-stage null) (q w))) ∣₂
      ST.∣ (λ w → Encoding.double-decode 4 (Split.SecondCoordinates.coordinate null (q w))) ∣₂
  pull null W q = Split.SecondCoordinates.pull null W q
