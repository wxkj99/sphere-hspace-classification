{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.ShortStableRecognition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (≤SumRight; ¬-<-zero)
import Cubical.Data.Empty as Empty
open import Hopf.StableRecognition using (CartanSerre; module Recognition)
open import Hopf.StableRecognitionFiniteGenerationInduction using (module FromStep)
open import Hopf.StableRecognitionGeometricGeneration using (finite-step)

-- To read degree d at height n + 1 it suffices to run the existing
-- finite induction with window parameter d: d ≤ (n + 1) + d.
cartan-serre : CartanSerre
cartan-serre zero d positive = Empty.rec (¬-<-zero positive)
cartan-serre (suc n) d _ = FromStep.Window.recognition finite-step d n d ≤SumRight
